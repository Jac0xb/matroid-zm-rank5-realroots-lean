module

public import ZmRank5RealRoots.Prop31Gamma5

/-!
# Sections 5.1(b) and 5.2: Rank `3 + 2` Separations and Two-Plane Unions

Proves `0 ≤ Δ₅(M) = z₁(M)² + 2 z₁(M) + 5 - 4 z₂(M)` for every simple rank-5 matroid `M` in:
1. **Section 5.1(b) (`simple_rank5_sep32_disc_nonneg`):** Rank `3 + 2` direct-sum separations
   `M = (M | S_A) ⊕ (M | L_B)` (`rk S_A = 3, rk L_B = 2`), with exact identity
   `Δ₅(M) = (w - 1 - a)² ≥ 0`.
2. **Section 5.2 Case 1 (`simple_rank5_parallel_conn_disc_nonneg`):** Parallel connections
   `S_A ∪ S_B = univ`, `S_A ∩ S_B = {p}`, `rk S_A = rk S_B = 3`, via the universal flat
   decomposition `F ↔ (F ∩ S_A, F ∩ S_B)`, exact formulas for `z₁(M), z₂(M)`, `2 T_A ≤ r_A(r_A - 1)`,
   and the sharp quadratic lower bound (`(w_B - 1 - d_A)² ≥ 0` if `r_A = 1`, `≥ 9` if `r_A, r_B ≥ 2`).
3. **Hyperplane survival helper (`parConn_hyp_survives_del`)** used by Crapo's single-element
   extension (`Sec52Case2Crapo.lean`) to reduce disjoint two-plane unions to Case 1.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section TwoPlaneAndSep32

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 0. Simple Matroid Utility Lemmas -/

lemma simple_rk_singleton (M : FinMatroid α) (hS : M.IsSimple) (x : α) :
    M.rk {x} = 1 := by
  simpa using hS {x} (by simp)

lemma simple_isFlat_singleton (M : FinMatroid α) (hS : M.IsSimple) (x : α) :
    M.IsFlat {x} := by
  intro y hy
  have hne : y ≠ x := fun h => hy (by simp [h])
  rw [simple_rk_singleton M hS x, hS (insert y {x}) (by rw [Finset.card_pair hne]),
    Finset.card_pair hne]
  omega

lemma simple_rk_pair (M : FinMatroid α) (hS : M.IsSimple) {x y : α} (hne : x ≠ y) :
    M.rk ({x, y} : Finset α) = 2 := by
  rw [hS {x, y} (by rw [Finset.card_pair hne]), Finset.card_pair hne]

lemma simple_rk_eq_one_iff (M : FinMatroid α) (hS : M.IsSimple) {F : Finset α}
    (hF : M.IsFlat F) :
    M.rk F = 1 ↔ ∃ x : α, F = {x} := by
  constructor
  · intro hr1
    have hne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, M.rk_empty] at hr1; omega
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, (M.eq_of_subset_of_rk_eq (simple_isFlat_singleton M hS x)
      (Finset.singleton_subset_iff.mpr hx) (by rw [simple_rk_singleton M hS x, hr1])).symm⟩
  · rintro ⟨x, rfl⟩; exact simple_rk_singleton M hS x

lemma simple_rk_eq_zero_iff (M : FinMatroid α) (hS : M.IsSimple) {F : Finset α}
    (hF : M.IsFlat F) :
    M.rk F = 0 ↔ F = ∅ := by
  constructor
  · intro hr0
    have hsub : ∅ ⊆ F := Finset.empty_subset F
    have hbot : M.IsFlat ∅ := by
      rw [← M.botFlat_eq_empty_of_isSimple hS]; exact M.isFlat_botFlat
    exact (M.eq_of_subset_of_rk_eq hbot hsub (by rw [M.rk_empty, hr0])).symm
  · rintro rfl; exact M.rk_empty

lemma rk_cl_insert_eq_succ (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F)
    {x : α} (hx : x ∉ F) :
    M.rk (M.cl (insert x F)) = M.rk F + 1 := by
  rw [M.rk_cl]
  have hlt := hF x hx
  have hle := M.rk_insert_le_add_one F x
  omega

lemma simple_rank5_z1_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5) :
    M.zPoly.coeff 1 = ((M.flats.filter (fun H => M.rk H = 4)).card : ℤ) := by
  rw [M.zPoly_coeff_one (by omega), hr, simple_slice_eq_filter M hS]

lemma simple_rank5_z2_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5) :
    M.zPoly.coeff 2 =
      ((M.flats.filter (fun P => M.rk P = 3)).card : ℤ) +
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2),
        (((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
         ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ)) := by
  rw [M.zPoly_coeff_two (by omega), hr]
  simp only [Nat.reduceSub, simple_slice_eq_filter M hS]
  congr 1
  refine Finset.sum_congr rfl fun L hL => ?_
  have hrL : M.rk L = 2 := (Finset.mem_filter.mp hL).2
  have h4 : M.slice L Finset.univ 2 = M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H) := by
    rw [simple_slice_above_eq_filter, hrL]
  have h3 : M.slice L Finset.univ 1 = M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P) := by
    rw [simple_slice_above_eq_filter, hrL]
  rw [h4, h3]

/-! ### 1. Section 5.1(b): Rank `3 + 2` Disconnected Separation -/

/-- For any direct-sum separation `rk A + rk Aᶜ = rank`, the rank function splits additively:
`rk S = rk (S ∩ A) + rk (S ∩ Aᶜ)`. -/
lemma rk_split_of_sep (M : FinMatroid α) {A : Finset α}
    (hsep : M.rk A + M.rk Aᶜ = M.rank) (S : Finset α) :
    M.rk S = M.rk (S ∩ A) + M.rk (S ∩ Aᶜ) := by
  have h1 : M.rk S ≤ M.rk (S ∩ A) + M.rk (S ∩ Aᶜ) := by
    have hsub := M.rk_submod (S ∩ A) (S ∩ Aᶜ)
    have hu : (S ∩ A) ∪ (S ∩ Aᶜ) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hi : (S ∩ A) ∩ (S ∩ Aᶜ) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false]; tauto
    rw [hu, hi, M.rk_empty] at hsub
    omega
  have h2 : M.rk (S ∪ A) + M.rk (S ∩ A) ≤ M.rk S + M.rk A := M.rk_submod S A
  have h3 : M.rank + M.rk (S ∩ Aᶜ) ≤ M.rk (S ∪ A) + M.rk Aᶜ := by
    have hsub := M.rk_submod (S ∪ A) Aᶜ
    have hu : (S ∪ A) ∪ Aᶜ = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
    have hi : (S ∪ A) ∩ Aᶜ = S ∩ Aᶜ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]; tauto
    rw [hu, hi] at hsub
    exact hsub
  omega

/-- In a simple matroid with a direct-sum separation `rk A + rk Aᶜ = rank`, `A` and `Aᶜ` are flats,
and `F` is a flat of `M` iff `F = F_A ∪ F_B` with `F_A ⊆ A` and `F_B ⊆ Aᶜ` flats of `M`. -/
lemma sep_flat_iff (M : FinMatroid α) (hS : M.IsSimple) {A : Finset α}
    (hsep : M.rk A + M.rk Aᶜ = M.rank) :
    M.IsFlat A ∧ M.IsFlat Aᶜ ∧
    (∀ F : Finset α, M.IsFlat F ↔ M.IsFlat (F ∩ A) ∧ M.IsFlat (F ∩ Aᶜ)) := by
  have hAflat : M.IsFlat A := by
    intro x hx
    have h := rk_split_of_sep M hsep (insert x A)
    have h1 : insert x A ∩ A = A := by ext y; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
    have h2 : insert x A ∩ Aᶜ = {x} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hyA, hyc⟩
        · rfl
        · exact (hyc hyA).elim
      · rintro rfl; exact ⟨Or.inl rfl, hx⟩
    rw [h1, h2, simple_rk_singleton M hS x] at h
    omega
  have hAcflat : M.IsFlat Aᶜ := by
    intro x hx
    have hxA : x ∈ A := by simpa using hx
    have h := rk_split_of_sep M hsep (insert x Aᶜ)
    have h1 : insert x Aᶜ ∩ A = {x} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hyc, hyA⟩
        · rfl
        · exact (hyc hyA).elim
      · rintro rfl; exact ⟨Or.inl rfl, hxA⟩
    have h2 : insert x Aᶜ ∩ Aᶜ = Aᶜ := by ext y; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
    rw [h1, h2, simple_rk_singleton M hS x] at h
    omega
  refine ⟨hAflat, hAcflat, fun F => ⟨fun hF => ⟨M.isFlat_inter hF hAflat, M.isFlat_inter hF hAcflat⟩, ?_⟩⟩
  rintro ⟨h1, h2⟩ x hx
  rw [rk_split_of_sep M hsep F, rk_split_of_sep M hsep (insert x F)]
  by_cases hxA : x ∈ A
  · have hi1 : insert x F ∩ A = insert x (F ∩ A) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hyF, hyA⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyF, hyA⟩
      · rintro (rfl | ⟨hyF, hyA⟩)
        · exact ⟨Or.inl rfl, hxA⟩
        · exact ⟨Or.inr hyF, hyA⟩
    have hi2 : insert x F ∩ Aᶜ = F ∩ Aᶜ := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]; constructor
      · rintro ⟨rfl | hyF, hyc⟩
        · exact (hyc hxA).elim
        · exact ⟨hyF, hyc⟩
      · rintro ⟨hyF, hyc⟩; exact ⟨Or.inr hyF, hyc⟩
    rw [hi1, hi2]
    have hlt := h1 x (fun h => hx (Finset.mem_inter.mp h).1)
    omega
  · have hi1 : insert x F ∩ A = F ∩ A := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hyF, hyA⟩
        · exact (hxA hyA).elim
        · exact ⟨hyF, hyA⟩
      · rintro ⟨hyF, hyA⟩; exact ⟨Or.inr hyF, hyA⟩
    have hi2 : insert x F ∩ Aᶜ = insert x (F ∩ Aᶜ) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]; constructor
      · rintro ⟨rfl | hyF, hyc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyF, hyc⟩
      · rintro (rfl | ⟨hyF, hyc⟩)
        · exact ⟨Or.inl rfl, hxA⟩
        · exact ⟨Or.inr hyF, hyc⟩
    rw [hi1, hi2]
    have hlt := h2 x (fun h => hx (Finset.mem_inter.mp h).1)
    omega

/-- **Section 5.1(b):** In a simple rank-5 matroid with a rank `3 + 2` separation
(`rk A = 3, rk Aᶜ = 2`), `Δ₅(M) = (w - 1 - a)² ≥ 0`. -/
theorem simple_rank5_sep32_disc_nonneg (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {A : Finset α} (hrA : M.rk A = 3) (hrAc : M.rk Aᶜ = 2) :
    0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  have hsep : M.rk A + M.rk Aᶜ = M.rank := by omega
  obtain ⟨hAflat, hAcflat, hflat_iff⟩ := sep_flat_iff M hS hsep
  let LA := M.flats.filter (fun L => L ⊆ A ∧ M.rk L = 2)
  let w : ℕ := LA.card
  let a : ℕ := Aᶜ.card
  let n : ℕ := A.card
  have hunion_flat : ∀ (F₁ F₂ : Finset α), M.IsFlat F₁ → F₁ ⊆ A → M.IsFlat F₂ → F₂ ⊆ Aᶜ →
      M.IsFlat (F₁ ∪ F₂) ∧ (F₁ ∪ F₂) ∩ A = F₁ ∧ (F₁ ∪ F₂) ∩ Aᶜ = F₂ ∧
      M.rk (F₁ ∪ F₂) = M.rk F₁ + M.rk F₂ := by
    intro F₁ F₂ h1 h1A h2 h2Ac
    have hi1 : (F₁ ∪ F₂) ∩ A = F₁ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxA⟩
        · exact hx1
        · exact ((Finset.mem_compl.mp (h2Ac hx2)) hxA).elim
      · intro hx1; exact ⟨Or.inl hx1, h1A hx1⟩
    have hi2 : (F₁ ∪ F₂) ∩ Aᶜ = F₂ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxAc⟩
        · exact ((Finset.mem_compl.mp hxAc) (h1A hx1)).elim
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, h2Ac hx2⟩
    refine ⟨(hflat_iff _).mpr ⟨hi1.symm ▸ h1, hi2.symm ▸ h2⟩, hi1, hi2, ?_⟩
    rw [rk_split_of_sep M hsep (F₁ ∪ F₂), hi1, hi2]
  have hAc_flat_rk2 : ∀ F : Finset α, M.IsFlat F → F ⊆ Aᶜ → M.rk F = 2 → F = Aᶜ :=
    fun F hF hsub hrF => M.eq_of_subset_of_rk_eq hF hsub (by omega)
  have hA_flat_rk3 : ∀ F : Finset α, M.IsFlat F → F ⊆ A → M.rk F = 3 → F = A :=
    fun F hF hsub hrF => M.eq_of_subset_of_rk_eq hF hsub (by omega)
  have hH4 : M.flats.filter (fun H => M.rk H = 4) =
      (Aᶜ.image (fun y => A ∪ {y})) ∪ (LA.image (fun L => L ∪ Aᶜ)) := by
    ext H
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_union, Finset.mem_image, LA]
    constructor
    · rintro ⟨hH, hrH⟩
      have hsp := rk_split_of_sep M hsep H
      have hH1 : M.IsFlat (H ∩ A) := ((hflat_iff H).mp hH).1
      have hH2 : M.IsFlat (H ∩ Aᶜ) := ((hflat_iff H).mp hH).2
      have hle1 : M.rk (H ∩ A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
      have hle2 : M.rk (H ∩ Aᶜ) ≤ 2 := hrAc ▸ M.rk_mono Finset.inter_subset_right
      have hHu : (H ∩ A) ∪ (H ∩ Aᶜ) = H := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hcases : (M.rk (H ∩ A) = 3 ∧ M.rk (H ∩ Aᶜ) = 1) ∨
          (M.rk (H ∩ A) = 2 ∧ M.rk (H ∩ Aᶜ) = 2) := by omega
      rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · left
        have heq1 : H ∩ A = A := hA_flat_rk3 _ hH1 Finset.inter_subset_right r1
        obtain ⟨y, hy⟩ := (simple_rk_eq_one_iff M hS hH2).mp r2
        have hyAc : y ∈ Aᶜ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
        exact ⟨y, hyAc, by rw [← heq1, ← hy, hHu]⟩
      · right
        have heq2 : H ∩ Aᶜ = Aᶜ := hAc_flat_rk2 _ hH2 Finset.inter_subset_right r2
        exact ⟨H ∩ A, ⟨hH1, Finset.inter_subset_right, r1⟩, by rw [← heq2, hHu]⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨L, ⟨hL, hLA, hrL⟩, rfl⟩)
      · have h := hunion_flat A {y} hAflat Finset.Subset.rfl (simple_isFlat_singleton M hS y)
          (Finset.singleton_subset_iff.mpr hy)
        exact ⟨h.1, by rw [h.2.2.2, hrA, simple_rk_singleton M hS y]⟩
      · have h := hunion_flat L Aᶜ hL hLA hAcflat Finset.Subset.rfl
        exact ⟨h.1, by rw [h.2.2.2, hrL, hrAc]⟩
  have hz1 : M.zPoly.coeff 1 = (w : ℤ) + (a : ℤ) := by
    rw [simple_rank5_z1_eq M hS hr, hH4]
    have hdisj : Disjoint (Aᶜ.image (fun y => A ∪ {y})) (LA.image (fun L => L ∪ Aᶜ)) := by
      refine Finset.disjoint_left.mpr fun H h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨L, hL, heq⟩
      have hl := Finset.mem_filter.mp hL
      have hsub : A ⊆ L ∪ Aᶜ := heq ▸ Finset.subset_union_left
      have hAL : A ⊆ L := fun x hx => by
        rcases Finset.mem_union.mp (hsub hx) with hxL | hxAc
        · exact hxL
        · exact ((Finset.mem_compl.mp hxAc) hx).elim
      have := M.rk_mono hAL; omega
    have hinj1 : Set.InjOn (fun y => A ∪ {y}) ((Aᶜ : Finset α) : Set α) := by
      intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      have h := hunion_flat A {y₁} hAflat Finset.Subset.rfl (simple_isFlat_singleton M hS y₁)
        (Finset.singleton_subset_iff.mpr hy₁)
      have h' := hunion_flat A {y₂} hAflat Finset.Subset.rfl (simple_isFlat_singleton M hS y₂)
        (Finset.singleton_subset_iff.mpr hy₂)
      have hsing : ({y₁} : Finset α) = {y₂} := by rw [← h.2.2.1, ← h'.2.2.1, heq]
      exact Finset.singleton_injective hsing
    have hinj2 : Set.InjOn (fun L => L ∪ Aᶜ) ((LA : Finset (Finset α)) : Set (Finset α)) := by
      intro L₁ hL₁ L₂ hL₂ heq
      dsimp only at heq
      have hl1 := Finset.mem_filter.mp hL₁
      have hl2 := Finset.mem_filter.mp hL₂
      have h1 := hunion_flat L₁ Aᶜ ((M.mem_flats_iff).mp hl1.1) hl1.2.1 hAcflat Finset.Subset.rfl
      have h2 := hunion_flat L₂ Aᶜ ((M.mem_flats_iff).mp hl2.1) hl2.2.1 hAcflat Finset.Subset.rfl
      rw [← h1.2.1, ← h2.2.1, heq]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2]
    push_cast; ring
  have hP3 : M.flats.filter (fun P => M.rk P = 3) =
      insert A (((LA ×ˢ Aᶜ).image (fun p => p.1 ∪ {p.2})) ∪ (A.image (fun x => {x} ∪ Aᶜ))) := by
    ext P
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, LA]
    constructor
    · rintro ⟨hP, hrP⟩
      have hsp := rk_split_of_sep M hsep P
      have hP1 : M.IsFlat (P ∩ A) := ((hflat_iff P).mp hP).1
      have hP2 : M.IsFlat (P ∩ Aᶜ) := ((hflat_iff P).mp hP).2
      have hle1 : M.rk (P ∩ A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
      have hle2 : M.rk (P ∩ Aᶜ) ≤ 2 := hrAc ▸ M.rk_mono Finset.inter_subset_right
      have hPu : (P ∩ A) ∪ (P ∩ Aᶜ) = P := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hcases : (M.rk (P ∩ A) = 3 ∧ M.rk (P ∩ Aᶜ) = 0) ∨
          (M.rk (P ∩ A) = 2 ∧ M.rk (P ∩ Aᶜ) = 1) ∨
          (M.rk (P ∩ A) = 1 ∧ M.rk (P ∩ Aᶜ) = 2) := by omega
      rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
      · left
        have heq1 : P ∩ A = A := hA_flat_rk3 _ hP1 Finset.inter_subset_right r1
        have heq2 : P ∩ Aᶜ = ∅ := (simple_rk_eq_zero_iff M hS hP2).mp r2
        rw [← hPu, heq1, heq2, Finset.union_empty]
      · right; left
        obtain ⟨y, hy⟩ := (simple_rk_eq_one_iff M hS hP2).mp r2
        have hyAc : y ∈ Aᶜ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
        exact ⟨(P ∩ A, y), ⟨⟨hP1, Finset.inter_subset_right, r1⟩, hyAc⟩, by rw [← hy, hPu]⟩
      · right; right
        obtain ⟨x, hx⟩ := (simple_rk_eq_one_iff M hS hP1).mp r1
        have hxA : x ∈ A := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
        have heq2 : P ∩ Aᶜ = Aᶜ := hAc_flat_rk2 _ hP2 Finset.inter_subset_right r2
        exact ⟨x, hxA, by rw [← hx, ← heq2, hPu]⟩
    · rintro (rfl | ⟨⟨L, y⟩, ⟨⟨hL, hLA, hrL⟩, hy⟩, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨hAflat, hrA⟩
      · have h := hunion_flat L {y} hL hLA (simple_isFlat_singleton M hS y)
          (Finset.singleton_subset_iff.mpr hy)
        exact ⟨h.1, by rw [h.2.2.2, hrL, simple_rk_singleton M hS y]⟩
      · have h := hunion_flat {x} Aᶜ (simple_isFlat_singleton M hS x)
          (Finset.singleton_subset_iff.mpr hx) hAcflat Finset.Subset.rfl
        exact ⟨h.1, by rw [h.2.2.2, simple_rk_singleton M hS x, hrAc]⟩
  have hW3 : (M.flats.filter (fun P => M.rk P = 3)).card = 1 + w * a + n := by
    rw [hP3]
    have hnotA : A ∉ ((LA ×ˢ Aᶜ).image (fun p => p.1 ∪ {p.2})) ∪ (A.image (fun x => {x} ∪ Aᶜ)) := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨L, y⟩, hm, heq⟩
        have hy := (Finset.mem_product.mp hm).2
        have hyA : y ∈ A := heq ▸ Finset.mem_union_right L (Finset.mem_singleton_self y)
        exact (Finset.mem_compl.mp hy) hyA
      · rcases Finset.mem_image.mp h2 with ⟨x, _, heq⟩
        have hAcne : Aᶜ.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hrAc; omega
        obtain ⟨y, hy⟩ := hAcne
        exact (Finset.mem_compl.mp hy) (heq ▸ Finset.mem_union_right {x} hy)
    have hdisj : Disjoint ((LA ×ˢ Aᶜ).image (fun p => p.1 ∪ {p.2}))
        (A.image (fun x => {x} ∪ Aᶜ)) := by
      refine Finset.disjoint_left.mpr fun P h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨⟨L, y⟩, hm, rfl⟩
      obtain ⟨hL, hy⟩ := Finset.mem_product.mp hm
      rcases Finset.mem_image.mp h2 with ⟨x, hx, heq⟩
      have hl := Finset.mem_filter.mp hL
      have hu1 := hunion_flat L {y} ((M.mem_flats_iff).mp hl.1) hl.2.1
        (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hy)
      have hu2 := hunion_flat {x} Aᶜ (simple_isFlat_singleton M hS x)
        (Finset.singleton_subset_iff.mpr hx) hAcflat Finset.Subset.rfl
      have hAc_eq : Aᶜ = {y} := by rw [← hu2.2.2.1, heq, hu1.2.2.1]
      rw [hAc_eq, simple_rk_singleton M hS y] at hrAc; omega
    have hinj1 : Set.InjOn (fun p : Finset α × α => p.1 ∪ {p.2})
        ((LA ×ˢ Aᶜ : Finset (Finset α × α)) : Set (Finset α × α)) := by
      intro ⟨L₁, y₁⟩ h1 ⟨L₂, y₂⟩ h2 heq
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1
      have hm2 := Finset.mem_product.mp h2
      have hl1 := Finset.mem_filter.mp hm1.1
      have hl2 := Finset.mem_filter.mp hm2.1
      have hu1 := hunion_flat L₁ {y₁} ((M.mem_flats_iff).mp hl1.1) hl1.2.1
        (simple_isFlat_singleton M hS y₁) (Finset.singleton_subset_iff.mpr hm1.2)
      have hu2 := hunion_flat L₂ {y₂} ((M.mem_flats_iff).mp hl2.1) hl2.2.1
        (simple_isFlat_singleton M hS y₂) (Finset.singleton_subset_iff.mpr hm2.2)
      have hLeq : L₁ = L₂ := by rw [← hu1.2.1, ← hu2.2.1, heq]
      have hyeq : y₁ = y₂ := Finset.singleton_injective (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
      exact Prod.ext hLeq hyeq
    have hinj2 : Set.InjOn (fun x => {x} ∪ Aᶜ) ((A : Finset α) : Set α) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      have hu1 := hunion_flat {x₁} Aᶜ (simple_isFlat_singleton M hS x₁)
        (Finset.singleton_subset_iff.mpr hx₁) hAcflat Finset.Subset.rfl
      have hu2 := hunion_flat {x₂} Aᶜ (simple_isFlat_singleton M hS x₂)
        (Finset.singleton_subset_iff.mpr hx₂) hAcflat Finset.Subset.rfl
      exact Finset.singleton_injective (by rw [← hu1.2.1, ← hu2.2.1, heq])
    rw [Finset.card_insert_of_notMem hnotA, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2, Finset.card_product]
    dsimp only [w, a, n]; ring
  have hsum_L2 :
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2),
        (((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
         ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ)) = (w : ℤ) - (n : ℤ) := by
    have hAc_mem : Aᶜ ∈ M.flats.filter (fun L => M.rk L = 2) :=
      Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hAcflat, hrAc⟩
    rw [Finset.sum_eq_single Aᶜ]
    · have hH_Ac : M.flats.filter (fun H => M.rk H = 4 ∧ Aᶜ ⊆ H) = LA.image (fun L => L ∪ Aᶜ) := by
        ext H
        rw [show (H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ Aᶜ ⊆ H)) ↔
          H ∈ M.flats.filter (fun H => M.rk H = 4) ∧ Aᶜ ⊆ H by simp [and_assoc]]
        rw [hH4, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hsub⟩
          · exfalso
            rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
            have hAc_sub : Aᶜ ⊆ {y} := fun z hz => by
              rcases Finset.mem_union.mp (hsub hz) with hzA | hzy
              · exact ((Finset.mem_compl.mp hz) hzA).elim
              · exact hzy
            have := M.rk_mono hAc_sub
            rw [simple_rk_singleton M hS y] at this; omega
          · exact h2
        · intro h2
          rcases Finset.mem_image.mp h2 with ⟨L, _, rfl⟩
          exact ⟨Or.inr h2, Finset.subset_union_right⟩
      have hP_Ac : M.flats.filter (fun P => M.rk P = 3 ∧ Aᶜ ⊆ P) = A.image (fun x => {x} ∪ Aᶜ) := by
        ext P
        rw [show (P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ Aᶜ ⊆ P)) ↔
          P ∈ M.flats.filter (fun P => M.rk P = 3) ∧ Aᶜ ⊆ P by simp [and_assoc]]
        rw [hP3, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hPA | h1 | h2, hsub⟩
          · exfalso
            rw [hPA] at hsub
            have hne : Aᶜ.Nonempty := by
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hrAc; omega
            obtain ⟨y, hy⟩ := hne
            exact (Finset.mem_compl.mp hy) (hsub hy)
          · exfalso
            rcases Finset.mem_image.mp h1 with ⟨⟨L, y⟩, hm, rfl⟩
            obtain ⟨hL, _⟩ := Finset.mem_product.mp hm
            have hl := Finset.mem_filter.mp hL
            have hAc_sub : Aᶜ ⊆ {y} := fun z hz => by
              rcases Finset.mem_union.mp (hsub hz) with hzL | hzy
              · exact ((Finset.mem_compl.mp hz) (hl.2.1 hzL)).elim
              · exact hzy
            have := M.rk_mono hAc_sub
            rw [simple_rk_singleton M hS y] at this; omega
          · exact h2
        · intro h2
          rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
          exact ⟨Or.inr (Or.inr h2), Finset.subset_union_right⟩
      have hinjH : Set.InjOn (fun L => L ∪ Aᶜ) ((LA : Finset (Finset α)) : Set (Finset α)) := by
        intro L₁ hL₁ L₂ hL₂ heq
        dsimp only at heq
        have hl1 := Finset.mem_filter.mp hL₁
        have hl2 := Finset.mem_filter.mp hL₂
        have h1 := hunion_flat L₁ Aᶜ ((M.mem_flats_iff).mp hl1.1) hl1.2.1 hAcflat Finset.Subset.rfl
        have h2 := hunion_flat L₂ Aᶜ ((M.mem_flats_iff).mp hl2.1) hl2.2.1 hAcflat Finset.Subset.rfl
        rw [← h1.2.1, ← h2.2.1, heq]
      have hinjP : Set.InjOn (fun x => {x} ∪ Aᶜ) ((A : Finset α) : Set α) := by
        intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        have hu1 := hunion_flat {x₁} Aᶜ (simple_isFlat_singleton M hS x₁)
          (Finset.singleton_subset_iff.mpr hx₁) hAcflat Finset.Subset.rfl
        have hu2 := hunion_flat {x₂} Aᶜ (simple_isFlat_singleton M hS x₂)
          (Finset.singleton_subset_iff.mpr hx₂) hAcflat Finset.Subset.rfl
        exact Finset.singleton_injective (by rw [← hu1.2.1, ← hu2.2.1, heq])
      rw [hH_Ac, hP_Ac, Finset.card_image_of_injOn hinjH, Finset.card_image_of_injOn hinjP]
    · intro L hL hneAc
      have hl := Finset.mem_filter.mp hL
      have hLf : M.IsFlat L := (M.mem_flats_iff).mp hl.1
      have hsp := rk_split_of_sep M hsep L
      have hL1 : M.IsFlat (L ∩ A) := ((hflat_iff L).mp hLf).1
      have hL2 : M.IsFlat (L ∩ Aᶜ) := ((hflat_iff L).mp hLf).2
      have hLu : (L ∩ A) ∪ (L ∩ Aᶜ) = L := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hnot2 : M.rk (L ∩ Aᶜ) ≠ 2 := fun h2 => by
        have h0 : M.rk (L ∩ A) = 0 := by omega
        have he1 : L ∩ A = ∅ := (simple_rk_eq_zero_iff M hS hL1).mp h0
        have he2 : L ∩ Aᶜ = Aᶜ := hAc_flat_rk2 _ hL2 Finset.inter_subset_right h2
        exact hneAc (by rw [← hLu, he1, he2, Finset.empty_union])
      have hle2 : M.rk (L ∩ Aᶜ) ≤ 2 := hrAc ▸ M.rk_mono Finset.inter_subset_right
      have hcases : (M.rk (L ∩ A) = 2 ∧ M.rk (L ∩ Aᶜ) = 0) ∨
          (M.rk (L ∩ A) = 1 ∧ M.rk (L ∩ Aᶜ) = 1) := by omega
      rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · have he2 : L ∩ Aᶜ = ∅ := (simple_rk_eq_zero_iff M hS hL2).mp r2
        have hLA_sub : L ⊆ A := fun x hx => by
          rcases Finset.mem_union.mp (hLu.symm ▸ hx) with hx1 | hx2
          · exact (Finset.mem_inter.mp hx1).2
          · rw [he2] at hx2; simp at hx2
        have hH_L : M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H) =
            insert (L ∪ Aᶜ) (Aᶜ.image (fun y => A ∪ {y})) := by
          ext H
          rw [show (H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)) ↔
            H ∈ M.flats.filter (fun H => M.rk H = 4) ∧ L ⊆ H by simp [and_assoc]]
          rw [hH4, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨h1 | h2, hsub⟩
            · exact Or.inr h1
            · left
              rcases Finset.mem_image.mp h2 with ⟨L', hL', rfl⟩
              have hl' := Finset.mem_filter.mp hL'
              have hLL' : L ⊆ L' := fun x hx => by
                rcases Finset.mem_union.mp (hsub hx) with hxL' | hxAc
                · exact hxL'
                · exact ((Finset.mem_compl.mp hxAc) (hLA_sub hx)).elim
              have heqL : L = L' := M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2, hl'.2.2])
              rw [heqL]
          · rintro (rfl | h1)
            · exact ⟨Or.inr (Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hl.1, hLA_sub, hl.2⟩, rfl⟩),
                Finset.subset_union_left⟩
            · rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
              exact ⟨Or.inl h1, hLA_sub.trans Finset.subset_union_left⟩
        have hP_L : M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P) =
            insert A (Aᶜ.image (fun y => L ∪ {y})) := by
          ext P
          rw [show (P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)) ↔
            P ∈ M.flats.filter (fun P => M.rk P = 3) ∧ L ⊆ P by simp [and_assoc]]
          rw [hP3, Finset.mem_insert, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h1 | h2, hsub⟩
            · exact Or.inl rfl
            · right
              rcases Finset.mem_image.mp h1 with ⟨⟨L', y⟩, hm, rfl⟩
              have hpm := Finset.mem_product.mp hm
              have hl' := Finset.mem_filter.mp hpm.1
              have hLL' : L ⊆ L' := fun x hx => by
                rcases Finset.mem_union.mp (hsub hx) with hxL' | hxy
                · exact hxL'
                · rw [Finset.mem_singleton.mp hxy] at hx
                  exact ((Finset.mem_compl.mp hpm.2) (hLA_sub hx)).elim
              have heqL : L = L' := M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2, hl'.2.2])
              exact Finset.mem_image.mpr ⟨y, hpm.2, by rw [heqL]⟩
            · exfalso
              rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
              have hLx : L ⊆ {x} := fun z hz => by
                rcases Finset.mem_union.mp (hsub hz) with hzx | hzAc
                · exact hzx
                · exact ((Finset.mem_compl.mp hzAc) (hLA_sub hz)).elim
              have := M.rk_mono hLx; rw [simple_rk_singleton M hS x] at this; omega
          · rintro (rfl | h1)
            · exact ⟨Or.inl rfl, hLA_sub⟩
            · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
              refine ⟨Or.inr (Or.inl (Finset.mem_image.mpr
                ⟨(L, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hl.1, hLA_sub, hl.2⟩, hy⟩, rfl⟩)),
                Finset.subset_union_left⟩
        have hnot1 : L ∪ Aᶜ ∉ Aᶜ.image (fun y => A ∪ {y}) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨y, _, heq⟩
          have hAL : A ⊆ L := fun x hx => by
            have : x ∈ L ∪ Aᶜ := heq ▸ Finset.mem_union_left {y} hx
            rcases Finset.mem_union.mp this with hxL | hxAc
            · exact hxL
            · exact ((Finset.mem_compl.mp hxAc) hx).elim
          have := M.rk_mono hAL; omega
        have hnot2 : A ∉ Aᶜ.image (fun y => L ∪ {y}) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, heq⟩
          exact (Finset.mem_compl.mp hy) (heq ▸ Finset.mem_union_right L (Finset.mem_singleton_self y))
        have hinj1 : Set.InjOn (fun y => A ∪ {y}) ((Aᶜ : Finset α) : Set α) := by
          intro y₁ hy₁ y₂ hy₂ heq
          dsimp only at heq
          have hu1 := hunion_flat A {y₁} hAflat Finset.Subset.rfl (simple_isFlat_singleton M hS y₁)
            (Finset.singleton_subset_iff.mpr hy₁)
          have hu2 := hunion_flat A {y₂} hAflat Finset.Subset.rfl (simple_isFlat_singleton M hS y₂)
            (Finset.singleton_subset_iff.mpr hy₂)
          exact Finset.singleton_injective (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
        have hinj2 : Set.InjOn (fun y => L ∪ {y}) ((Aᶜ : Finset α) : Set α) := by
          intro y₁ hy₁ y₂ hy₂ heq
          dsimp only at heq
          have hu1 := hunion_flat L {y₁} hLf hLA_sub (simple_isFlat_singleton M hS y₁)
            (Finset.singleton_subset_iff.mpr hy₁)
          have hu2 := hunion_flat L {y₂} hLf hLA_sub (simple_isFlat_singleton M hS y₂)
            (Finset.singleton_subset_iff.mpr hy₂)
          exact Finset.singleton_injective (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
        rw [hH_L, hP_L, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
          Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
        ring
      · obtain ⟨x, hx⟩ := (simple_rk_eq_one_iff M hS hL1).mp r1
        obtain ⟨y, hy⟩ := (simple_rk_eq_one_iff M hS hL2).mp r2
        have hxA : x ∈ A := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
        have hyAc : y ∈ Aᶜ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
        have hLeq : L = {x} ∪ {y} := by rw [← hLu, hx, hy]
        let LAx := LA.filter (fun K => x ∈ K)
        have hH_L : M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H) =
            insert (A ∪ {y}) (LAx.image (fun K => K ∪ Aᶜ)) := by
          ext H
          rw [show (H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)) ↔
            H ∈ M.flats.filter (fun H => M.rk H = 4) ∧ L ⊆ H by simp [and_assoc]]
          rw [hH4, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨h1 | h2, hsub⟩
            · left
              rcases Finset.mem_image.mp h1 with ⟨y', _, rfl⟩
              have hyin : y ∈ A ∪ {y'} := hsub (hLeq ▸ Finset.mem_union_right {x} (Finset.mem_singleton_self y))
              rcases Finset.mem_union.mp hyin with hyA | hyy'
              · exact ((Finset.mem_compl.mp hyAc) hyA).elim
              · rw [Finset.mem_singleton.mp hyy']
            · right
              rcases Finset.mem_image.mp h2 with ⟨K, hK, rfl⟩
              have hxin : x ∈ K ∪ Aᶜ := hsub (hLeq ▸ Finset.mem_union_left {y} (Finset.mem_singleton_self x))
              rcases Finset.mem_union.mp hxin with hxK | hxAc
              · exact Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨hK, hxK⟩, rfl⟩
              · exact ((Finset.mem_compl.mp hxAc) hxA).elim
          · rintro (rfl | h2)
            · refine ⟨Or.inl (Finset.mem_image.mpr ⟨y, hyAc, rfl⟩), ?_⟩
              rw [hLeq]; exact Finset.union_subset_union (Finset.singleton_subset_iff.mpr hxA) Finset.Subset.rfl
            · rcases Finset.mem_image.mp h2 with ⟨K, hK, rfl⟩
              have hkm := Finset.mem_filter.mp hK
              refine ⟨Or.inr (Finset.mem_image.mpr ⟨K, hkm.1, rfl⟩), ?_⟩
              rw [hLeq]; exact Finset.union_subset_union (Finset.singleton_subset_iff.mpr hkm.2)
                (Finset.singleton_subset_iff.mpr hyAc)
        have hP_L : M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P) =
            insert ({x} ∪ Aᶜ) (LAx.image (fun K => K ∪ {y})) := by
          ext P
          rw [show (P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)) ↔
            P ∈ M.flats.filter (fun P => M.rk P = 3) ∧ L ⊆ P by simp [and_assoc]]
          rw [hP3, Finset.mem_insert, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h1 | h2, hsub⟩
            · exfalso
              exact (Finset.mem_compl.mp hyAc) (hsub (hLeq ▸ Finset.mem_union_right {x} (Finset.mem_singleton_self y)))
            · right
              rcases Finset.mem_image.mp h1 with ⟨⟨K, y'⟩, hm, rfl⟩
              have hpm := Finset.mem_product.mp hm
              have hKsub : K ⊆ A := (Finset.mem_filter.mp hpm.1).2.1
              have hxin : x ∈ K ∪ {y'} := hsub (hLeq ▸ Finset.mem_union_left {y} (Finset.mem_singleton_self x))
              have hyin : y ∈ K ∪ {y'} := hsub (hLeq ▸ Finset.mem_union_right {x} (Finset.mem_singleton_self y))
              have hxK : x ∈ K := by
                rcases Finset.mem_union.mp hxin with h | h
                · exact h
                · exact ((Finset.mem_compl.mp hpm.2) (Finset.mem_singleton.mp h ▸ hxA)).elim
              have hyy' : y = y' := by
                rcases Finset.mem_union.mp hyin with h | h
                · exact ((Finset.mem_compl.mp hyAc) (hKsub h)).elim
                · exact Finset.mem_singleton.mp h
              subst hyy'
              exact Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨hpm.1, hxK⟩, rfl⟩
            · left
              rcases Finset.mem_image.mp h2 with ⟨x', _, rfl⟩
              have hxin : x ∈ {x'} ∪ Aᶜ := hsub (hLeq ▸ Finset.mem_union_left {y} (Finset.mem_singleton_self x))
              rcases Finset.mem_union.mp hxin with hxx' | hxAc
              · rw [Finset.mem_singleton.mp hxx']
              · exact ((Finset.mem_compl.mp hxAc) hxA).elim
          · rintro (rfl | h1)
            · refine ⟨Or.inr (Or.inr (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)), ?_⟩
              rw [hLeq]; exact Finset.union_subset_union Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hyAc)
            · rcases Finset.mem_image.mp h1 with ⟨K, hK, rfl⟩
              have hkm := Finset.mem_filter.mp hK
              refine ⟨Or.inr (Or.inl (Finset.mem_image.mpr ⟨(K, y), Finset.mem_product.mpr ⟨hkm.1, hyAc⟩, rfl⟩)), ?_⟩
              rw [hLeq]; exact Finset.union_subset_union (Finset.singleton_subset_iff.mpr hkm.2) Finset.Subset.rfl
        have hnot1 : A ∪ {y} ∉ LAx.image (fun K => K ∪ Aᶜ) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨K, hK, heq⟩
          have hk := Finset.mem_filter.mp (Finset.mem_filter.mp hK).1
          have hAK : A ⊆ K := fun z hz => by
            rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left {y} hz) with hzK | hzAc
            · exact hzK
            · exact ((Finset.mem_compl.mp hzAc) hz).elim
          have := M.rk_mono hAK; omega
        have hnot2 : {x} ∪ Aᶜ ∉ LAx.image (fun K => K ∪ {y}) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨K, hK, heq⟩
          have hk := Finset.mem_filter.mp (Finset.mem_filter.mp hK).1
          have hAc_sub : Aᶜ ⊆ {y} := fun z hz => by
            rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right {x} hz) with hzK | hzy
            · exact ((Finset.mem_compl.mp hz) (hk.2.1 hzK)).elim
            · exact hzy
          have := M.rk_mono hAc_sub; rw [simple_rk_singleton M hS y] at this; omega
        have hinj1 : Set.InjOn (fun K => K ∪ Aᶜ) ((LAx : Finset (Finset α)) : Set (Finset α)) := by
          intro K₁ h1 K₂ h2 heq
          dsimp only at heq
          have hk1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
          have hk2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
          have hu1 := hunion_flat K₁ Aᶜ ((M.mem_flats_iff).mp hk1.1) hk1.2.1 hAcflat Finset.Subset.rfl
          have hu2 := hunion_flat K₂ Aᶜ ((M.mem_flats_iff).mp hk2.1) hk2.2.1 hAcflat Finset.Subset.rfl
          rw [← hu1.2.1, ← hu2.2.1, heq]
        have hinj2 : Set.InjOn (fun K => K ∪ {y}) ((LAx : Finset (Finset α)) : Set (Finset α)) := by
          intro K₁ h1 K₂ h2 heq
          dsimp only at heq
          have hk1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
          have hk2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
          have hu1 := hunion_flat K₁ {y} ((M.mem_flats_iff).mp hk1.1) hk1.2.1
            (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyAc)
          have hu2 := hunion_flat K₂ {y} ((M.mem_flats_iff).mp hk2.1) hk2.2.1
            (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyAc)
          rw [← hu1.2.1, ← hu2.2.1, heq]
        rw [hH_L, hP_L, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
          Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
        ring
    · intro hnot; exact (hnot hAc_mem).elim
  have hz2 : M.zPoly.coeff 2 = (w : ℤ) * (a : ℤ) + (w : ℤ) + 1 := by
    rw [simple_rank5_z2_eq M hS hr, hW3, hsum_L2]
    push_cast; ring
  rw [hz1, hz2]
  have hid : ((w : ℤ) + (a : ℤ)) ^ 2 + 2 * ((w : ℤ) + (a : ℤ)) + 5 -
      4 * ((w : ℤ) * (a : ℤ) + (w : ℤ) + 1) = ((w : ℤ) - 1 - (a : ℤ)) ^ 2 := by ring
  rw [hid]
  exact sq_nonneg _

/-! ### 2. Section 5.2 Case 1: Parallel Connection `S_A ⊕_p S_B` (`S_A ∩ S_B = {p}`) -/

/-- Exact rank formula for any subset containing the shared point `p` of a two-plane union
`S_A ∪ S_B = univ`, `S_A ∩ S_B = {p}` in a simple rank-5 matroid. -/
lemma parConn_rk_of_mem (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α} (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p})
    {S : Finset α} (hpS : p ∈ S) :
    M.rk S + 1 = M.rk (S ∩ S_A) + M.rk (S ∩ S_B) := by
  have hpAB : p ∈ S_A ∩ S_B := hi ▸ Finset.mem_singleton_self p
  have h1 : M.rk S + 1 ≤ M.rk (S ∩ S_A) + M.rk (S ∩ S_B) := by
    have hsub := M.rk_submod (S ∩ S_A) (S ∩ S_B)
    have hsu : (S ∩ S_A) ∪ (S ∩ S_B) = S := by
      rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
    have hsi : (S ∩ S_A) ∩ (S ∩ S_B) = {p} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hxA⟩, ⟨_, hxB⟩⟩
        exact Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩)
      · intro hxp
        rw [hxp]
        exact ⟨⟨hpS, (Finset.mem_inter.mp hpAB).1⟩, ⟨hpS, (Finset.mem_inter.mp hpAB).2⟩⟩
    rw [hsu, hsi, simple_rk_singleton M hS p] at hsub
    omega
  have h2 : M.rk (S ∪ S_A) + M.rk (S ∩ S_A) ≤ M.rk S + M.rk S_A := M.rk_submod S S_A
  have h3 : M.rank + M.rk (S ∩ S_B) ≤ M.rk (S ∪ S_A) + M.rk S_B := by
    have hsub := M.rk_submod (S ∪ S_A) S_B
    have hsu : (S ∪ S_A) ∪ S_B = Finset.univ := by
      rw [Finset.union_assoc, hu]; exact Finset.union_eq_right.mpr (Finset.subset_univ _)
    have hsi : (S ∪ S_A) ∩ S_B = S ∩ S_B := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS | hxA, hxB⟩
        · exact ⟨hxS, hxB⟩
        · have hxp : x = p := Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩)
          exact ⟨hxp ▸ hpS, hxB⟩
      · rintro ⟨hxS, hxB⟩; exact ⟨Or.inl hxS, hxB⟩
    rw [hsu, hsi] at hsub
    exact hsub
  omega

/-- Universal flat characterization for a parallel connection `S_A ⊕_p S_B`:
`F` is a flat of `M` iff `F = F_A ∪ F_B` with `F_A ⊆ S_A`, `F_B ⊆ S_B` flats of `M` and
`(p ∈ F_A ↔ p ∈ F_B)`, with exact rank `rk(F) = rk(F_A) + rk(F_B) - 1_{p ∈ F}`. -/
lemma parConn_flat_iff (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    (∀ F : Finset α, M.IsFlat F →
      M.IsFlat (F ∩ S_A) ∧ M.IsFlat (F ∩ S_B) ∧
      M.rk F + (if p ∈ F then 1 else 0) = M.rk (F ∩ S_A) + M.rk (F ∩ S_B)) ∧
    (∀ F_A F_B : Finset α, M.IsFlat F_A → F_A ⊆ S_A → M.IsFlat F_B → F_B ⊆ S_B →
      (p ∈ F_A ↔ p ∈ F_B) →
      M.IsFlat (F_A ∪ F_B) ∧ (F_A ∪ F_B) ∩ S_A = F_A ∧ (F_A ∪ F_B) ∩ S_B = F_B ∧
      M.rk (F_A ∪ F_B) + (if p ∈ F_A then 1 else 0) = M.rk F_A + M.rk F_B) := by
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  have hfwd : ∀ F : Finset α, M.IsFlat F →
      M.IsFlat (F ∩ S_A) ∧ M.IsFlat (F ∩ S_B) ∧
      M.rk F + (if p ∈ F then 1 else 0) = M.rk (F ∩ S_A) + M.rk (F ∩ S_B) := by
    intro F hF
    have hFA : M.IsFlat (F ∩ S_A) := M.isFlat_inter hF hSA
    have hFB : M.IsFlat (F ∩ S_B) := M.isFlat_inter hF hSB
    refine ⟨hFA, hFB, ?_⟩
    by_cases hpF : p ∈ F
    · simp only [hpF, ↓reduceIte]
      exact parConn_rk_of_mem M hS hr hrA hrB hu hi hpF
    · simp only [hpF, ↓reduceIte, add_zero]
      have h1 := parConn_rk_of_mem M hS hr hrA hrB hu hi (Finset.mem_insert_self p F)
      have hiA : insert p F ∩ S_A = insert p (F ∩ S_A) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl h) (fun h => Or.inr ⟨h, h2⟩),
          fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hpA⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
      have hiB : insert p F ∩ S_B = insert p (F ∩ S_B) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl h) (fun h => Or.inr ⟨h, h2⟩),
          fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hpB⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
      rw [hiA, hiB] at h1
      have hltF := hF p hpF
      have hleF := M.rk_insert_le_add_one F p
      have hltA := hFA p (fun h => hpF (Finset.mem_inter.mp h).1)
      have hleA := M.rk_insert_le_add_one (F ∩ S_A) p
      have hltB := hFB p (fun h => hpF (Finset.mem_inter.mp h).1)
      have hleB := M.rk_insert_le_add_one (F ∩ S_B) p
      omega
  refine ⟨hfwd, ?_⟩
  intro F_A F_B hFA hsubA hFB hsubB hpeq
  have hiA : (F_A ∪ F_B) ∩ S_A = F_A := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxB, hxSA⟩
      · exact hxA
      · have hxp : x = p := Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxSA, hsubB hxB⟩)
        exact hxp ▸ hpeq.mpr (hxp ▸ hxB)
    · intro hxA; exact ⟨Or.inl hxA, hsubA hxA⟩
  have hiB : (F_A ∪ F_B) ∩ S_B = F_B := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxB, hxSB⟩
      · have hxp : x = p := Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hsubA hxA, hxSB⟩)
        exact hxp ▸ hpeq.mp (hxp ▸ hxA)
      · exact hxB
    · intro hxB; exact ⟨Or.inr hxB, hsubB hxB⟩
  by_cases hpFA : p ∈ F_A
  · have hpFB : p ∈ F_B := hpeq.mp hpFA
    have hpU : p ∈ F_A ∪ F_B := Finset.mem_union_left F_B hpFA
    have hrU : M.rk (F_A ∪ F_B) + 1 = M.rk F_A + M.rk F_B := by
      have h := parConn_rk_of_mem M hS hr hrA hrB hu hi hpU
      rwa [hiA, hiB] at h
    have hflatU : M.IsFlat (F_A ∪ F_B) := by
      intro x hx
      have h := parConn_rk_of_mem M hS hr hrA hrB hu hi (Finset.mem_insert_of_mem hpU : p ∈ insert x (F_A ∪ F_B))
      have hx_in : x ∈ S_A ∨ x ∈ S_B := Finset.mem_union.mp (hu ▸ Finset.mem_univ x)
      have hne_p : x ≠ p := fun hxp => hx (hxp ▸ hpU)
      rcases hx_in with hxSA | hxSB
      · have hxnotSB : x ∉ S_B := fun h => hne_p (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxSA, h⟩))
        have hjA : insert x (F_A ∪ F_B) ∩ S_A = insert x F_A := by
          rw [Finset.insert_inter_of_mem hxSA, hiA]
        have hjB : insert x (F_A ∪ F_B) ∩ S_B = F_B := by
          rw [Finset.insert_inter_of_notMem hxnotSB, hiB]
        rw [hjA, hjB] at h
        have hlt := hFA x (fun h => hx (Finset.mem_union_left F_B h))
        omega
      · have hxnotSA : x ∉ S_A := fun h => hne_p (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨h, hxSB⟩))
        have hjA : insert x (F_A ∪ F_B) ∩ S_A = F_A := by
          rw [Finset.insert_inter_of_notMem hxnotSA, hiA]
        have hjB : insert x (F_A ∪ F_B) ∩ S_B = insert x F_B := by
          rw [Finset.insert_inter_of_mem hxSB, hiB]
        rw [hjA, hjB] at h
        have hlt := hFB x (fun h => hx (Finset.mem_union_right F_A h))
        omega
    exact ⟨hflatU, hiA, hiB, by simp [hpFA, hrU]⟩
  · have hpFB : p ∉ F_B := fun h => hpFA (hpeq.mpr h)
    have hdisjAB : F_A ∩ F_B = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
      rintro ⟨hxA, hxB⟩
      have hxp : x = p := Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hsubA hxA, hsubB hxB⟩)
      exact hpFA (hxp ▸ hxA)
    have hrU_le : M.rk (F_A ∪ F_B) ≤ M.rk F_A + M.rk F_B := by
      have hsub := M.rk_submod F_A F_B
      rw [hdisjAB, M.rk_empty] at hsub; omega
    have hrU_ins_p : M.rk (insert p (F_A ∪ F_B)) = M.rk F_A + M.rk F_B + 1 := by
      have h := parConn_rk_of_mem M hS hr hrA hrB hu hi (Finset.mem_insert_self p (F_A ∪ F_B))
      rw [Finset.insert_inter_of_mem hpA, Finset.insert_inter_of_mem hpB, hiA, hiB] at h
      have hltA := hFA p hpFA; have hleA := M.rk_insert_le_add_one F_A p
      have hltB := hFB p hpFB; have hleB := M.rk_insert_le_add_one F_B p
      omega
    have hrU : M.rk (F_A ∪ F_B) = M.rk F_A + M.rk F_B := by
      have hle := M.rk_insert_le_add_one (F_A ∪ F_B) p
      omega
    have hflatU : M.IsFlat (F_A ∪ F_B) := by
      intro x hx
      by_cases hxp : x = p
      · subst hxp; omega
      · have hx_in : x ∈ S_A ∨ x ∈ S_B := Finset.mem_union.mp (hu ▸ Finset.mem_univ x)
        rcases hx_in with hxSA | hxSB
        · have hxnotSB : x ∉ S_B := fun h => hxp (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxSA, h⟩))
          have hltA : M.rk F_A < M.rk (insert x F_A) := hFA x (fun h => hx (Finset.mem_union_left F_B h))
          have hleA : M.rk (insert x F_A) ≤ M.rk F_A + 1 := M.rk_insert_le_add_one F_A x
          have hltB : M.rk F_B < M.rk (insert p F_B) := hFB p hpFB
          have hleB : M.rk (insert p F_B) ≤ M.rk F_B + 1 := M.rk_insert_le_add_one F_B p
          have hpar := parConn_rk_of_mem M hS hr hrA hrB hu hi
            (Finset.mem_insert_self p (insert x (F_A ∪ F_B)))
          rw [Finset.insert_inter_of_mem hpA, Finset.insert_inter_of_mem hpB,
            Finset.insert_inter_of_mem hxSA, Finset.insert_inter_of_notMem hxnotSB, hiA, hiB] at hpar
          by_cases hpin : M.rk (insert p (insert x F_A)) = M.rk (insert x F_A)
          · have hpcl : p ∈ M.cl (insert x F_A) := (M.mem_cl_iff).mpr hpin
            have hpclU : p ∈ M.cl (insert x (F_A ∪ F_B)) :=
              M.cl_subset_of_isFlat (M.isFlat_cl _)
                ((Finset.insert_subset_insert x Finset.subset_union_left).trans (M.subset_cl _)) hpcl
            have hreq : M.rk (insert p (insert x (F_A ∪ F_B))) = M.rk (insert x (F_A ∪ F_B)) :=
              (M.mem_cl_iff).mp hpclU
            omega
          · have hge : M.rk (insert x F_A) ≤ M.rk (insert p (insert x F_A)) :=
              M.rk_mono (Finset.subset_insert p _)
            have hle_p := M.rk_insert_le_add_one (insert x (F_A ∪ F_B)) p
            omega
        · have hxnotSA : x ∉ S_A := fun h => hxp (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨h, hxSB⟩))
          have hltB : M.rk F_B < M.rk (insert x F_B) := hFB x (fun h => hx (Finset.mem_union_right F_A h))
          have hleB : M.rk (insert x F_B) ≤ M.rk F_B + 1 := M.rk_insert_le_add_one F_B x
          have hltA : M.rk F_A < M.rk (insert p F_A) := hFA p hpFA
          have hleA : M.rk (insert p F_A) ≤ M.rk F_A + 1 := M.rk_insert_le_add_one F_A p
          have hpar := parConn_rk_of_mem M hS hr hrA hrB hu hi
            (Finset.mem_insert_self p (insert x (F_A ∪ F_B)))
          rw [Finset.insert_inter_of_mem hpA, Finset.insert_inter_of_mem hpB,
            Finset.insert_inter_of_notMem hxnotSA, Finset.insert_inter_of_mem hxSB, hiA, hiB] at hpar
          by_cases hpin : M.rk (insert p (insert x F_B)) = M.rk (insert x F_B)
          · have hpcl : p ∈ M.cl (insert x F_B) := (M.mem_cl_iff).mpr hpin
            have hpclU : p ∈ M.cl (insert x (F_A ∪ F_B)) :=
              M.cl_subset_of_isFlat (M.isFlat_cl _)
                ((Finset.insert_subset_insert x Finset.subset_union_right).trans (M.subset_cl _)) hpcl
            have hreq : M.rk (insert p (insert x (F_A ∪ F_B))) = M.rk (insert x (F_A ∪ F_B)) :=
              (M.mem_cl_iff).mp hpclU
            omega
          · have hge : M.rk (insert x F_B) ≤ M.rk (insert p (insert x F_B)) :=
              M.rk_mono (Finset.subset_insert p _)
            have hle_p := M.rk_insert_le_add_one (insert x (F_A ∪ F_B)) p
            omega
    exact ⟨hflatU, hiA, hiB, by simp [hpFA, hrU]⟩

/-- Lines inside `S` through `p`. -/
private noncomputable def parD (M : FinMatroid α) (S : Finset α) (p : α) : Finset (Finset α) :=
  M.flats.filter (fun L => L ⊆ S ∧ M.rk L = 2 ∧ p ∈ L)

/-- Lines inside `S` missing `p`. -/
private noncomputable def parR (M : FinMatroid α) (S : Finset α) (p : α) : Finset (Finset α) :=
  M.flats.filter (fun L => L ⊆ S ∧ M.rk L = 2 ∧ p ∉ L)

/-- Basic counts in a rank-3 flat `S` containing `p` in a simple matroid:
`2 ≤ d(p)`, `1 ≤ r`, `1 ≤ r(x)` for `x ∈ S \ {p}`, `d(x) = 1`, and `2 * T ≤ r * (r - 1)`. -/
private lemma rank3_flat_parConn_stats (M : FinMatroid α) (hS : M.IsSimple)
    {S : Finset α} {p : α} (hSF : M.IsFlat S) (hrS : M.rk S = 3) (hpS : p ∈ S) :
    2 ≤ (parD M S p).card ∧
    1 ≤ (parR M S p).card ∧
    (∀ x ∈ S.erase p, 1 ≤ ((parR M S p).filter (fun L => x ∈ L)).card) ∧
    (∀ x ∈ S.erase p, ((parD M S p).filter (fun L => x ∈ L)).card = 1) ∧
    2 * (∑ x ∈ S.erase p, (((parR M S p).filter (fun L => x ∈ L)).card - 1)) ≤
      (parR M S p).card * ((parR M S p).card - 1) := by
  let D := parD M S p
  let R := parR M S p
  have hne1 : (S.erase p).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsub : S ⊆ {p} := fun y hy => by
      by_contra hne
      exact (Finset.notMem_empty y) (h ▸ Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hne, hy⟩)
    have := M.rk_mono hsub; rw [simple_rk_singleton M hS p] at this; omega
  obtain ⟨x₁, hx1⟩ := hne1
  have hx1p : x₁ ≠ p := (Finset.mem_erase.mp hx1).1
  have hx1S : x₁ ∈ S := (Finset.mem_erase.mp hx1).2
  let L₁ := M.cl {p, x₁}
  have hL1_rk : M.rk L₁ = 2 := by rw [M.rk_cl, simple_rk_pair M hS hx1p.symm]
  have hL1_sub : L₁ ⊆ S := M.cl_subset_of_isFlat hSF (Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr hx1S))
  have hne2 : (S \ L₁).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have := M.rk_mono h; omega
  obtain ⟨x₂, hx2⟩ := hne2
  have hx2S : x₂ ∈ S := (Finset.mem_sdiff.mp hx2).1
  have hx2notL1 : x₂ ∉ L₁ := (Finset.mem_sdiff.mp hx2).2
  have hx2p : x₂ ≠ p := fun h => hx2notL1 (M.subset_cl _ (by simp [h]))
  let L₂ := M.cl {p, x₂}
  have hL2_rk : M.rk L₂ = 2 := by rw [M.rk_cl, simple_rk_pair M hS hx2p.symm]
  have hL2_sub : L₂ ⊆ S := M.cl_subset_of_isFlat hSF (Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr hx2S))
  have hL12_ne : L₁ ≠ L₂ := fun h => hx2notL1 (h ▸ M.subset_cl _ (by simp))
  have hD_ge2 : 2 ≤ D.card := by
    have hsub : ({L₁, L₂} : Finset (Finset α)) ⊆ D := by
      intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr (M.isFlat_cl _), hL1_sub, hL1_rk,
          M.subset_cl _ (by simp)⟩
      · rw [Finset.mem_singleton.mp hL]
        exact Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr (M.isFlat_cl _), hL2_sub, hL2_rk,
          M.subset_cl _ (by simp)⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hL12_ne] at this
  have hRx_ge1 : ∀ x ∈ S.erase p, 1 ≤ (R.filter (fun L => x ∈ L)).card := by
    intro x hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    let Lpx := M.cl {p, x}
    have hLpx_rk : M.rk Lpx = 2 := by rw [M.rk_cl, simple_rk_pair M hS hxp.symm]
    have hnot : (S \ Lpx).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have := M.rk_mono h; omega
    obtain ⟨y, hy⟩ := hnot
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hynot : y ∉ Lpx := (Finset.mem_sdiff.mp hy).2
    have hyx : y ≠ x := fun h => hynot (M.subset_cl _ (by simp [h]))
    let Lxy := M.cl {x, y}
    have hLxy_rk : M.rk Lxy = 2 := by rw [M.rk_cl, simple_rk_pair M hS hyx.symm]
    have hpnot : p ∉ Lxy := fun hpLxy => by
      have hsub : Lpx ⊆ Lxy := M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset hpLxy (Finset.singleton_subset_iff.mpr (M.subset_cl _ (by simp))))
      have heq : Lpx = Lxy := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub (by omega)
      exact hynot (heq ▸ M.subset_cl _ (by simp))
    have hmem : Lxy ∈ R.filter (fun L => x ∈ L) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr (M.isFlat_cl _),
        M.cl_subset_of_isFlat hSF (Finset.insert_subset hxS (Finset.singleton_subset_iff.mpr hyS)),
        hLxy_rk, hpnot⟩, M.subset_cl _ (by simp)⟩
    exact Finset.card_pos.mpr ⟨Lxy, hmem⟩
  have hR_ge1 : 1 ≤ R.card := by
    have := hRx_ge1 x₁ hx1
    exact le_trans this (Finset.card_le_card (Finset.filter_subset _ R))
  have hDx_eq1 : ∀ x ∈ S.erase p, (D.filter (fun L => x ∈ L)).card = 1 := by
    intro x hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have heq : D.filter (fun L => x ∈ L) = {M.cl {p, x}} := by
      ext L
      simp only [D, parD, Finset.mem_filter, M.mem_flats_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hL, _, hrL, hpL⟩, hxL⟩
        have hsub : M.cl {p, x} ⊆ L := M.cl_subset_of_isFlat hL
          (Finset.insert_subset hpL (Finset.singleton_subset_iff.mpr hxL))
        exact (M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub
          (by rw [M.rk_cl, simple_rk_pair M hS hxp.symm, hrL])).symm
      · rintro rfl
        exact ⟨⟨M.isFlat_cl _,
          M.cl_subset_of_isFlat hSF (Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr hxS)),
          by rw [M.rk_cl, simple_rk_pair M hS hxp.symm], M.subset_cl _ (by simp)⟩,
          M.subset_cl _ (by simp)⟩
    rw [heq, Finset.card_singleton]
  have hT_bound : 2 * (∑ x ∈ S.erase p, ((R.filter (fun L => x ∈ L)).card - 1)) ≤
      R.card * (R.card - 1) := by
    have h1 : 2 * (∑ x ∈ S.erase p, ((R.filter (fun L => x ∈ L)).card - 1)) ≤
        ∑ x ∈ S.erase p, ((R.filter (fun L => x ∈ L)).offDiag).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.offDiag_card]
      set k := (R.filter (fun L => x ∈ L)).card
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [Nat.mul_succ (k + 2) (k + 1)]
        have hle : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
        omega
    have h2 : ∑ x ∈ S.erase p, ((R.filter (fun L => x ∈ L)).offDiag).card ≤ (R.offDiag).card := by
      have hdisj : ((S.erase p : Finset α) : Set α).PairwiseDisjoint
          (fun x => (R.filter (fun L => x ∈ L)).offDiag) := by
        intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun pair hp1 hp2 => ?_
        rw [Finset.mem_offDiag] at hp1 hp2
        have h1L := Finset.mem_filter.mp hp1.1
        have h2L := Finset.mem_filter.mp hp1.2.1
        have h1L' := Finset.mem_filter.mp hp2.1
        have h2L' := Finset.mem_filter.mp hp2.2.1
        have hL1f := (M.mem_flats_iff).mp (Finset.mem_filter.mp h1L.1).1
        have hL2f := (M.mem_flats_iff).mp (Finset.mem_filter.mp h2L.1).1
        have hL1r := (Finset.mem_filter.mp h1L.1).2.2.1
        have hL2r := (Finset.mem_filter.mp h2L.1).2.2.1
        have hsub : ({x₁, x₂} : Finset α) ⊆ pair.1 ∩ pair.2 :=
          Finset.insert_subset (Finset.mem_inter.mpr ⟨h1L.2, h2L.2⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h1L'.2, h2L'.2⟩))
        have hge2 : 2 ≤ M.rk (pair.1 ∩ pair.2) := by
          have := M.rk_mono hsub; rwa [simple_rk_pair M hS hne] at this
        have hle2 : M.rk (pair.1 ∩ pair.2) ≤ 2 := hL1r ▸ M.rk_mono Finset.inter_subset_left
        have heq1 : pair.1 ∩ pair.2 = pair.1 :=
          M.eq_of_subset_of_rk_eq (M.isFlat_inter hL1f hL2f) Finset.inter_subset_left (by omega)
        have heq2 : pair.1 ∩ pair.2 = pair.2 :=
          M.eq_of_subset_of_rk_eq (M.isFlat_inter hL1f hL2f) Finset.inter_subset_right (by omega)
        exact hp1.2.2 (heq1.symm.trans heq2)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun pair hp => ?_
      rcases Finset.mem_biUnion.mp hp with ⟨x, _, hpx⟩
      rw [Finset.mem_offDiag] at hpx ⊢
      exact ⟨(Finset.mem_filter.mp hpx.1).1, (Finset.mem_filter.mp hpx.2.1).1, hpx.2.2⟩
    have hcard_off : (R.offDiag).card = R.card * (R.card - 1) := by
      rw [Finset.offDiag_card]
      cases hR : R.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  exact ⟨hD_ge2, hR_ge1, hRx_ge1, hDx_eq1, hT_bound⟩

/-- Subset containment of parallel-connection flats factors componentwise across `(S_A, S_B)`. -/
private lemma parConn_sub_reconstruct (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p})
    {F₁ F₂ G₁ G₂ : Finset α}
    (hF1 : M.IsFlat F₁) (hsF1 : F₁ ⊆ S_A) (hF2 : M.IsFlat F₂) (hsF2 : F₂ ⊆ S_B) (hpF : p ∈ F₁ ↔ p ∈ F₂)
    (hG1 : M.IsFlat G₁) (hsG1 : G₁ ⊆ S_A) (hG2 : M.IsFlat G₂) (hsG2 : G₂ ⊆ S_B) (hpG : p ∈ G₁ ↔ p ∈ G₂) :
    F₁ ∪ F₂ ⊆ G₁ ∪ G₂ ↔ F₁ ⊆ G₁ ∧ F₂ ⊆ G₂ := by
  have hbwd := (parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi).2
  have huF := hbwd F₁ F₂ hF1 hsF1 hF2 hsF2 hpF
  have huG := hbwd G₁ G₂ hG1 hsG1 hG2 hsG2 hpG
  constructor
  · intro hsub
    exact ⟨by rw [← huF.2.1, ← huG.2.1]; exact Finset.inter_subset_inter_right hsub,
      by rw [← huF.2.2.1, ← huG.2.2.1]; exact Finset.inter_subset_inter_right hsub⟩
  · rintro ⟨h1, h2⟩; exact Finset.union_subset_union h1 h2

/-- Classification and cardinality of rank-4 flats (hyperplanes) in `S_A ⊕_p S_B`. -/
private lemma parConn_classify_H4 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    M.flats.filter (fun H => M.rk H = 4) =
      (parD M S_A p).image (fun L => L ∪ S_B) ∪
      (parD M S_B p).image (fun L => S_A ∪ L) ∪
      (parR M S_A p ×ˢ parR M S_B p).image (fun q => q.1 ∪ q.2) ∧
    (M.flats.filter (fun H => M.rk H = 4)).card =
      (parD M S_A p).card + (parD M S_B p).card + (parR M S_A p).card * (parR M S_B p).card := by
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  obtain ⟨hfwd, hbwd⟩ := parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi
  have hF_rec : ∀ F : Finset α, (F ∩ S_A) ∪ (F ∩ S_B) = F := fun F => by
    rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
  let DA := parD M S_A p
  let RA := parR M S_A p
  let DB := parD M S_B p
  let RB := parR M S_B p
  let H_DA := DA.image (fun L => L ∪ S_B)
  let H_DB := DB.image (fun L => S_A ∪ L)
  let H_RR := (RA ×ˢ RB).image (fun q => q.1 ∪ q.2)
  have hH4 : M.flats.filter (fun H => M.rk H = 4) = H_DA ∪ H_DB ∪ H_RR := by
    ext H
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, H_DA, H_DB, H_RR, DA, DB, RA, RB, parD, parR]
    constructor
    · rintro ⟨hH, hrH⟩
      obtain ⟨hFA, hFB, hrk⟩ := hfwd H hH
      have hleA : M.rk (H ∩ S_A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
      have hleB : M.rk (H ∩ S_B) ≤ 3 := hrB ▸ M.rk_mono Finset.inter_subset_right
      by_cases hpH : p ∈ H
      · simp only [hpH, ↓reduceIte] at hrk
        have hcases : (M.rk (H ∩ S_A) = 2 ∧ M.rk (H ∩ S_B) = 3) ∨
            (M.rk (H ∩ S_A) = 3 ∧ M.rk (H ∩ S_B) = 2) := by omega
        rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · left; left
          have hBeq : H ∩ S_B = S_B := M.eq_of_subset_of_rk_eq hFB Finset.inter_subset_right (by omega)
          exact ⟨H ∩ S_A, ⟨hFA, Finset.inter_subset_right, r1, Finset.mem_inter.mpr ⟨hpH, hpA⟩⟩,
            by rw [← hBeq, hF_rec H]⟩
        · left; right
          have hAeq : H ∩ S_A = S_A := M.eq_of_subset_of_rk_eq hFA Finset.inter_subset_right (by omega)
          exact ⟨H ∩ S_B, ⟨hFB, Finset.inter_subset_right, r2, Finset.mem_inter.mpr ⟨hpH, hpB⟩⟩,
            by rw [← hAeq, hF_rec H]⟩
      · simp only [hpH, ↓reduceIte, add_zero] at hrk
        have hltA : M.rk (H ∩ S_A) < 3 := by
          by_contra hge
          have hAeq : H ∩ S_A = S_A := M.eq_of_subset_of_rk_eq hFA Finset.inter_subset_right (by omega)
          exact hpH (Finset.mem_inter.mp (hAeq.symm ▸ hpA)).1
        have hltB : M.rk (H ∩ S_B) < 3 := by
          by_contra hge
          have hBeq : H ∩ S_B = S_B := M.eq_of_subset_of_rk_eq hFB Finset.inter_subset_right (by omega)
          exact hpH (Finset.mem_inter.mp (hBeq.symm ▸ hpB)).1
        have hrA2 : M.rk (H ∩ S_A) = 2 := by omega
        have hrB2 : M.rk (H ∩ S_B) = 2 := by omega
        right
        exact ⟨(H ∩ S_A, H ∩ S_B),
          ⟨⟨hFA, Finset.inter_subset_right, hrA2, fun h => hpH (Finset.mem_inter.mp h).1⟩,
           ⟨hFB, Finset.inter_subset_right, hrB2, fun h => hpH (Finset.mem_inter.mp h).1⟩⟩,
          hF_rec H⟩
    · rintro ((⟨L, ⟨hL, hsub, hrL, hpL⟩, rfl⟩ | ⟨L, ⟨hL, hsub, hrL, hpL⟩, rfl⟩) |
        ⟨⟨LA', LB'⟩, ⟨⟨hLA, hsA, hrLA, hpLA⟩, ⟨hLB, hsB, hrLB, hpLB⟩⟩, rfl⟩)
      · have h := hbwd L S_B hL hsub hSB Finset.Subset.rfl (by simp [hpL, hpB])
        have hrk := h.2.2.2; simp only [hpL, ↓reduceIte, hrL, hrB] at hrk
        exact ⟨h.1, by omega⟩
      · have h := hbwd S_A L hSA Finset.Subset.rfl hL hsub (by simp [hpA, hpL])
        have hrk := h.2.2.2; simp only [hpA, ↓reduceIte, hrA, hrL] at hrk
        exact ⟨h.1, by omega⟩
      · have h := hbwd LA' LB' hLA hsA hLB hsB (by simp [hpLA, hpLB])
        have hrk := h.2.2.2; simp only [hpLA, ↓reduceIte, add_zero, hrLA, hrLB] at hrk
        exact ⟨h.1, by omega⟩
  refine ⟨hH4, ?_⟩
  rw [hH4]
  have hd1 : Disjoint H_DA H_DB := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨L₁, hL1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨L₂, hL2, heq⟩
    have hl1 := Finset.mem_filter.mp hL1
    have hl2 := Finset.mem_filter.mp hL2
    have hu1 := hbwd L₁ S_B ((M.mem_flats_iff).mp hl1.1) hl1.2.1 hSB Finset.Subset.rfl (by simp [hl1.2.2.2, hpB])
    have hu2 := hbwd S_A L₂ hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hl2.1) hl2.2.1 (by simp [hpA, hl2.2.2.2])
    have hEq : L₁ = S_A := hu1.2.1.symm.trans (by rw [← heq]; exact hu2.2.1)
    have h2' := hl1.2.2.1; rw [hEq, hrA] at h2'; omega
  have hd2 : Disjoint (H_DA ∪ H_DB) H_RR := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨⟨LA', LB'⟩, hm, rfl⟩
    have hpm := Finset.mem_product.mp hm
    have hpnot : p ∉ LA' ∪ LB' := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp hpm.1).2.2.2 h
      · exact (Finset.mem_filter.mp hpm.2).2.2.2 h
    rcases Finset.mem_union.mp h1 with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨L, _, heq⟩
      exact hpnot (heq ▸ Finset.mem_union_right L hpB)
    · rcases Finset.mem_image.mp hB with ⟨L, _, heq⟩
      exact hpnot (heq ▸ Finset.mem_union_left L hpA)
  have hiDA : Set.InjOn (fun L => L ∪ S_B) ((DA : Finset (Finset α)) : Set (Finset α)) :=
    fun L₁ h1 L₂ h2 heq => by
      dsimp only at heq
      have hl1 := Finset.mem_filter.mp h1; have hl2 := Finset.mem_filter.mp h2
      have hu1 := hbwd L₁ S_B ((M.mem_flats_iff).mp hl1.1) hl1.2.1 hSB Finset.Subset.rfl (by simp [hl1.2.2.2, hpB])
      have hu2 := hbwd L₂ S_B ((M.mem_flats_iff).mp hl2.1) hl2.2.1 hSB Finset.Subset.rfl (by simp [hl2.2.2.2, hpB])
      rw [← hu1.2.1, ← hu2.2.1, heq]
  have hiDB : Set.InjOn (fun L => S_A ∪ L) ((DB : Finset (Finset α)) : Set (Finset α)) :=
    fun L₁ h1 L₂ h2 heq => by
      dsimp only at heq
      have hl1 := Finset.mem_filter.mp h1; have hl2 := Finset.mem_filter.mp h2
      have hu1 := hbwd S_A L₁ hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hl1.1) hl1.2.1 (by simp [hpA, hl1.2.2.2])
      have hu2 := hbwd S_A L₂ hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hl2.1) hl2.2.1 (by simp [hpA, hl2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  have hiRR : Set.InjOn (fun q : Finset α × Finset α => q.1 ∪ q.2)
      ((RA ×ˢ RB : Finset (Finset α × Finset α)) : Set (Finset α × Finset α)) :=
    fun ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have ha1 := Finset.mem_filter.mp hm1.1; have hb1 := Finset.mem_filter.mp hm1.2
      have ha2 := Finset.mem_filter.mp hm2.1; have hb2 := Finset.mem_filter.mp hm2.2
      have hu1 := hbwd A1 B1 ((M.mem_flats_iff).mp ha1.1) ha1.2.1 ((M.mem_flats_iff).mp hb1.1) hb1.2.1
        (by simp [ha1.2.2.2, hb1.2.2.2])
      have hu2 := hbwd A2 B2 ((M.mem_flats_iff).mp ha2.1) ha2.2.1 ((M.mem_flats_iff).mp hb2.1) hb2.2.1
        (by simp [ha2.2.2.2, hb2.2.2.2])
      exact Prod.ext (by rw [← hu1.2.1, ← hu2.2.1, heq]) (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injOn hiDA, Finset.card_image_of_injOn hiDB,
    Finset.card_image_of_injOn hiRR, Finset.card_product]

/-- Classification and cardinality of rank-3 flats (planes) in `S_A ⊕_p S_B`. -/
private lemma parConn_classify_P3 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    M.flats.filter (fun P => M.rk P = 3) =
      ({S_A, S_B} : Finset (Finset α)) ∪
      (parD M S_A p ×ˢ parD M S_B p).image (fun q => q.1 ∪ q.2) ∪
      (parR M S_A p ×ˢ S_B.erase p).image (fun q => q.1 ∪ {q.2}) ∪
      (S_A.erase p ×ˢ parR M S_B p).image (fun q => {q.1} ∪ q.2) ∧
    (M.flats.filter (fun P => M.rk P = 3)).card =
      2 + (parD M S_A p).card * (parD M S_B p).card +
        (parR M S_A p).card * (S_B.erase p).card +
        (S_A.erase p).card * (parR M S_B p).card := by
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  obtain ⟨hfwd, hbwd⟩ := parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi
  have hF_rec : ∀ F : Finset α, (F ∩ S_A) ∪ (F ∩ S_B) = F := fun F => by
    rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
  let DA := parD M S_A p
  let RA := parR M S_A p
  let DB := parD M S_B p
  let RB := parR M S_B p
  let P_AB : Finset (Finset α) := {S_A, S_B}
  let P_DD := (DA ×ˢ DB).image (fun q => q.1 ∪ q.2)
  let P_Ry := (RA ×ˢ S_B.erase p).image (fun q => q.1 ∪ {q.2})
  let P_xR := (S_A.erase p ×ˢ RB).image (fun q => {q.1} ∪ q.2)
  have hP3 : M.flats.filter (fun P => M.rk P = 3) = P_AB ∪ P_DD ∪ P_Ry ∪ P_xR := by
    ext P
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
      P_AB, P_DD, P_Ry, P_xR, DA, DB, RA, RB, parD, parR]
    constructor
    · rintro ⟨hP, hrP⟩
      obtain ⟨hFA, hFB, hrk⟩ := hfwd P hP
      have hleA : M.rk (P ∩ S_A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
      have hleB : M.rk (P ∩ S_B) ≤ 3 := hrB ▸ M.rk_mono Finset.inter_subset_right
      by_cases hpP : p ∈ P
      · simp only [hpP, ↓reduceIte] at hrk
        have hgeA : 1 ≤ M.rk (P ∩ S_A) := by
          have := M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpP, hpA⟩))
          rwa [simple_rk_singleton M hS p] at this
        have hgeB : 1 ≤ M.rk (P ∩ S_B) := by
          have := M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpP, hpB⟩))
          rwa [simple_rk_singleton M hS p] at this
        have hcases : (M.rk (P ∩ S_A) = 3 ∧ M.rk (P ∩ S_B) = 1) ∨
            (M.rk (P ∩ S_A) = 1 ∧ M.rk (P ∩ S_B) = 3) ∨
            (M.rk (P ∩ S_A) = 2 ∧ M.rk (P ∩ S_B) = 2) := by omega
        rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
        · left; left; left; left
          have hAeq : P ∩ S_A = S_A := M.eq_of_subset_of_rk_eq hFA Finset.inter_subset_right (by omega)
          have hBeq : P ∩ S_B = {p} := (M.eq_of_subset_of_rk_eq (simple_isFlat_singleton M hS p)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpP, hpB⟩))
            (by rw [simple_rk_singleton M hS p, r2])).symm
          rw [← hF_rec P, hAeq, hBeq, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hpA)]
        · left; left; left; right
          have hBeq : P ∩ S_B = S_B := M.eq_of_subset_of_rk_eq hFB Finset.inter_subset_right (by omega)
          have hAeq : P ∩ S_A = {p} := (M.eq_of_subset_of_rk_eq (simple_isFlat_singleton M hS p)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpP, hpA⟩))
            (by rw [simple_rk_singleton M hS p, r1])).symm
          rw [← hF_rec P, hAeq, hBeq, Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hpB)]
        · left; left; right
          exact ⟨(P ∩ S_A, P ∩ S_B),
            ⟨⟨hFA, Finset.inter_subset_right, r1, Finset.mem_inter.mpr ⟨hpP, hpA⟩⟩,
             ⟨hFB, Finset.inter_subset_right, r2, Finset.mem_inter.mpr ⟨hpP, hpB⟩⟩⟩,
            hF_rec P⟩
      · simp only [hpP, ↓reduceIte, add_zero] at hrk
        have hltA : M.rk (P ∩ S_A) < 3 := by
          by_contra hge
          have hAeq : P ∩ S_A = S_A := M.eq_of_subset_of_rk_eq hFA Finset.inter_subset_right (by omega)
          exact hpP (Finset.mem_inter.mp (hAeq.symm ▸ hpA)).1
        have hltB : M.rk (P ∩ S_B) < 3 := by
          by_contra hge
          have hBeq : P ∩ S_B = S_B := M.eq_of_subset_of_rk_eq hFB Finset.inter_subset_right (by omega)
          exact hpP (Finset.mem_inter.mp (hBeq.symm ▸ hpB)).1
        have hcases : (M.rk (P ∩ S_A) = 2 ∧ M.rk (P ∩ S_B) = 1) ∨
            (M.rk (P ∩ S_A) = 1 ∧ M.rk (P ∩ S_B) = 2) := by omega
        rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · left; right
          obtain ⟨y, hy⟩ := (simple_rk_eq_one_iff M hS hFB).mp r2
          have hyin := Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)
          have hyp : y ≠ p := fun h => hpP (h ▸ hyin.1)
          exact ⟨(P ∩ S_A, y),
            ⟨⟨hFA, Finset.inter_subset_right, r1, fun h => hpP (Finset.mem_inter.mp h).1⟩, ⟨hyp, hyin.2⟩⟩,
            by rw [← hy, hF_rec P]⟩
        · right
          obtain ⟨x, hx⟩ := (simple_rk_eq_one_iff M hS hFA).mp r1
          have hxin := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
          have hxp : x ≠ p := fun h => hpP (h ▸ hxin.1)
          exact ⟨(x, P ∩ S_B),
            ⟨⟨hxp, hxin.2⟩, ⟨hFB, Finset.inter_subset_right, r2, fun h => hpP (Finset.mem_inter.mp h).1⟩⟩,
            by rw [← hx, hF_rec P]⟩
    · rintro (((hAB | hDD) | hRy) | hxR)
      · rcases hAB with rfl | rfl
        · exact ⟨hSA, hrA⟩
        · exact ⟨hSB, hrB⟩
      · rcases hDD with ⟨⟨LA', LB'⟩, ⟨⟨hLA, hsA, hrLA, hpLA⟩, ⟨hLB, hsB, hrLB, hpLB⟩⟩, rfl⟩
        have h := hbwd LA' LB' hLA hsA hLB hsB (by simp [hpLA, hpLB])
        have hrk := h.2.2.2; simp only [hpLA, ↓reduceIte, hrLA, hrLB] at hrk
        exact ⟨h.1, by dsimp only; omega⟩
      · rcases hRy with ⟨⟨LA', y⟩, ⟨⟨hLA, hsA, hrLA, hpLA⟩, ⟨hyp, hyB⟩⟩, rfl⟩
        have h := hbwd LA' {y} hLA hsA (simple_isFlat_singleton M hS y)
          (Finset.singleton_subset_iff.mpr hyB) (by simp [hpLA, hyp.symm])
        have hrk := h.2.2.2; simp only [hpLA, ↓reduceIte, add_zero, hrLA, simple_rk_singleton M hS y] at hrk
        exact ⟨h.1, by omega⟩
      · rcases hxR with ⟨⟨x, LB'⟩, ⟨⟨hxp, hxA⟩, ⟨hLB, hsB, hrLB, hpLB⟩⟩, rfl⟩
        have h := hbwd {x} LB' (simple_isFlat_singleton M hS x)
          (Finset.singleton_subset_iff.mpr hxA) hLB hsB (by simp [hxp.symm, hpLB])
        have hrk := h.2.2.2
        simp only [Finset.mem_singleton, hxp.symm, ↓reduceIte, add_zero, hrLB, simple_rk_singleton M hS x] at hrk
        exact ⟨h.1, by omega⟩
  refine ⟨hP3, ?_⟩
  rw [hP3]
  have hAB_ne : S_A ≠ S_B := fun h => by
    have h1 : S_A = {p} := by rw [← hi, h, Finset.inter_self]
    rw [h1, simple_rk_singleton M hS p] at hrA; omega
  have hd1 : Disjoint P_AB P_DD := Finset.disjoint_left.mpr fun P h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨⟨LA', LB'⟩, hm, rfl⟩
    have hpm := Finset.mem_product.mp hm
    have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
    have hu1 := hbwd LA' LB' ((M.mem_flats_iff).mp ha.1) ha.2.1 ((M.mem_flats_iff).mp hb.1) hb.2.1
      (by simp [ha.2.2.2, hb.2.2.2])
    rcases Finset.mem_insert.mp h1 with hA | hB
    · have hEq : LA' = S_A := by rw [← hu1.2.1, hA, Finset.inter_self]
      have h2' := ha.2.2.1; rw [hEq, hrA] at h2'; omega
    · have hEq : LB' = S_B := by rw [← hu1.2.2.1, Finset.mem_singleton.mp hB, Finset.inter_self]
      have h2' := hb.2.2.1; rw [hEq, hrB] at h2'; omega
  have hd2 : Disjoint (P_AB ∪ P_DD) P_Ry := Finset.disjoint_left.mpr fun P h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨⟨LA', y⟩, hm, rfl⟩
    have hpm := Finset.mem_product.mp hm
    have hpnot : p ∉ LA' ∪ {y} := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp hpm.1).2.2.2 h
      · exact (Finset.mem_erase.mp hpm.2).1 (Finset.mem_singleton.mp h).symm
    rcases Finset.mem_union.mp h1 with hAB | hDD
    · rcases Finset.mem_insert.mp hAB with hA | hB
      · exact hpnot (hA ▸ hpA)
      · exact hpnot ((Finset.mem_singleton.mp hB) ▸ hpB)
    · rcases Finset.mem_image.mp hDD with ⟨⟨LA1, LB1⟩, hm1, heq⟩
      exact hpnot (heq ▸ Finset.mem_union_left LB1 (Finset.mem_filter.mp (Finset.mem_product.mp hm1).1).2.2.2)
  have hd3 : Disjoint (P_AB ∪ P_DD ∪ P_Ry) P_xR := Finset.disjoint_left.mpr fun P h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨⟨x, LB'⟩, hm, rfl⟩
    have hpm := Finset.mem_product.mp hm
    have hb := Finset.mem_filter.mp hpm.2
    have hxp := (Finset.mem_erase.mp hpm.1).1
    have hxA := (Finset.mem_erase.mp hpm.1).2
    have hu2 := hbwd {x} LB' (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
      ((M.mem_flats_iff).mp hb.1) hb.2.1 (by simp [hxp.symm, hb.2.2.2])
    have hpnot : p ∉ ({x} : Finset α) ∪ LB' := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact hxp (Finset.mem_singleton.mp h).symm
      · exact hb.2.2.2 h
    rcases Finset.mem_union.mp h1 with h12 | hRy
    · rcases Finset.mem_union.mp h12 with hAB | hDD
      · rcases Finset.mem_insert.mp hAB with hA | hB
        · exact hpnot (hA ▸ hpA)
        · exact hpnot ((Finset.mem_singleton.mp hB) ▸ hpB)
      · rcases Finset.mem_image.mp hDD with ⟨⟨LA1, LB1⟩, hm1, heq⟩
        exact hpnot (heq ▸ Finset.mem_union_left LB1 (Finset.mem_filter.mp (Finset.mem_product.mp hm1).1).2.2.2)
    · rcases Finset.mem_image.mp hRy with ⟨⟨LA1, y⟩, hm1, heq⟩
      have hpm1 := Finset.mem_product.mp hm1
      have ha1 := Finset.mem_filter.mp hpm1.1
      have hyp := (Finset.mem_erase.mp hpm1.2).1
      have hyB := (Finset.mem_erase.mp hpm1.2).2
      have hu1 := hbwd LA1 {y} ((M.mem_flats_iff).mp ha1.1) ha1.2.1
        (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [ha1.2.2.2, hyp.symm])
      have hLA1_eq : LA1 = {x} := by rw [← hu1.2.1, heq, hu2.2.1]
      have h2' := ha1.2.2.1; rw [hLA1_eq, simple_rk_singleton M hS x] at h2'; omega
  have hiDD : Set.InjOn (fun q : Finset α × Finset α => q.1 ∪ q.2)
      ((DA ×ˢ DB : Finset (Finset α × Finset α)) : Set (Finset α × Finset α)) :=
    fun ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have ha1 := Finset.mem_filter.mp hm1.1; have hb1 := Finset.mem_filter.mp hm1.2
      have ha2 := Finset.mem_filter.mp hm2.1; have hb2 := Finset.mem_filter.mp hm2.2
      have hu1 := hbwd A1 B1 ((M.mem_flats_iff).mp ha1.1) ha1.2.1 ((M.mem_flats_iff).mp hb1.1) hb1.2.1
        (by simp [ha1.2.2.2, hb1.2.2.2])
      have hu2 := hbwd A2 B2 ((M.mem_flats_iff).mp ha2.1) ha2.2.1 ((M.mem_flats_iff).mp hb2.1) hb2.2.1
        (by simp [ha2.2.2.2, hb2.2.2.2])
      exact Prod.ext (by rw [← hu1.2.1, ← hu2.2.1, heq]) (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
  have hiRy : Set.InjOn (fun q : Finset α × α => q.1 ∪ {q.2})
      ((RA ×ˢ S_B.erase p : Finset (Finset α × α)) : Set (Finset α × α)) :=
    fun ⟨A1, y1⟩ h1 ⟨A2, y2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have ha1 := Finset.mem_filter.mp hm1.1; have ha2 := Finset.mem_filter.mp hm2.1
      have hy1 := Finset.mem_erase.mp hm1.2; have hy2 := Finset.mem_erase.mp hm2.2
      have hu1 := hbwd A1 {y1} ((M.mem_flats_iff).mp ha1.1) ha1.2.1
        (simple_isFlat_singleton M hS y1) (Finset.singleton_subset_iff.mpr hy1.2) (by simp [ha1.2.2.2, hy1.1.symm])
      have hu2 := hbwd A2 {y2} ((M.mem_flats_iff).mp ha2.1) ha2.2.1
        (simple_isFlat_singleton M hS y2) (Finset.singleton_subset_iff.mpr hy2.2) (by simp [ha2.2.2.2, hy2.1.symm])
      exact Prod.ext (by rw [← hu1.2.1, ← hu2.2.1, heq])
        (Finset.singleton_injective (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq]))
  have hixR : Set.InjOn (fun q : α × Finset α => {q.1} ∪ q.2)
      ((S_A.erase p ×ˢ RB : Finset (α × Finset α)) : Set (α × Finset α)) :=
    fun ⟨x1, B1⟩ h1 ⟨x2, B2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have hb1 := Finset.mem_filter.mp hm1.2; have hb2 := Finset.mem_filter.mp hm2.2
      have hx1 := Finset.mem_erase.mp hm1.1; have hx2 := Finset.mem_erase.mp hm2.1
      have hu1 := hbwd {x1} B1 (simple_isFlat_singleton M hS x1) (Finset.singleton_subset_iff.mpr hx1.2)
        ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hx1.1.symm, hb1.2.2.2])
      have hu2 := hbwd {x2} B2 (simple_isFlat_singleton M hS x2) (Finset.singleton_subset_iff.mpr hx2.2)
        ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hx2.1.symm, hb2.2.2.2])
      exact Prod.ext (Finset.singleton_injective (by rw [← hu1.2.1, ← hu2.2.1, heq]))
        (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, Finset.card_pair hAB_ne,
    Finset.card_image_of_injOn hiDD, Finset.card_image_of_injOn hiRy,
    Finset.card_image_of_injOn hixR, Finset.card_product, Finset.card_product, Finset.card_product]

/-- Classification and disjointness of rank-2 flats (lines) in `S_A ⊕_p S_B`. -/
private lemma parConn_classify_L2 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    let DA := parD M S_A p
    let RA := parR M S_A p
    let DB := parD M S_B p
    let RB := parR M S_B p
    let L_cross := (S_A.erase p ×ˢ S_B.erase p).image (fun q => ({q.1} : Finset α) ∪ {q.2})
    M.flats.filter (fun L => M.rk L = 2) = DA ∪ DB ∪ RA ∪ RB ∪ L_cross ∧
    Disjoint DA DB ∧ Disjoint (DA ∪ DB) RA ∧ Disjoint (DA ∪ DB ∪ RA) RB ∧
    Disjoint (DA ∪ DB ∪ RA ∪ RB) L_cross ∧
    Set.InjOn (fun q : α × α => ({q.1} : Finset α) ∪ {q.2})
      ((S_A.erase p ×ˢ S_B.erase p : Finset (α × α)) : Set (α × α)) := by
  intro DA RA DB RB L_cross
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  obtain ⟨hfwd, hbwd⟩ := parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi
  have hF_rec : ∀ F : Finset α, (F ∩ S_A) ∪ (F ∩ S_B) = F := fun F => by
    rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
  have hL2 : M.flats.filter (fun L => M.rk L = 2) = DA ∪ DB ∪ RA ∪ RB ∪ L_cross := by
    ext L
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase, DA, DB, RA, RB, L_cross, parD, parR]
    constructor
    · rintro ⟨hL, hrL⟩
      obtain ⟨hFA, hFB, hrk⟩ := hfwd L hL
      by_cases hpL : p ∈ L
      · simp only [hpL, ↓reduceIte] at hrk
        have hgeA : 1 ≤ M.rk (L ∩ S_A) := by
          have := M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpL, hpA⟩))
          rwa [simple_rk_singleton M hS p] at this
        have hgeB : 1 ≤ M.rk (L ∩ S_B) := by
          have := M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpL, hpB⟩))
          rwa [simple_rk_singleton M hS p] at this
        have hcases : (M.rk (L ∩ S_A) = 2 ∧ M.rk (L ∩ S_B) = 1) ∨
            (M.rk (L ∩ S_A) = 1 ∧ M.rk (L ∩ S_B) = 2) := by omega
        rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · left; left; left; left
          have hBeq : L ∩ S_B = {p} := (M.eq_of_subset_of_rk_eq (simple_isFlat_singleton M hS p)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpL, hpB⟩))
            (by rw [simple_rk_singleton M hS p, r2])).symm
          have hsub : L ⊆ S_A := fun x hx => by
            rcases Finset.mem_union.mp (hF_rec L ▸ hx) with h1 | h2
            · exact (Finset.mem_inter.mp h1).2
            · rw [hBeq] at h2; rw [Finset.mem_singleton.mp h2]; exact hpA
          exact ⟨hL, hsub, hrL, hpL⟩
        · left; left; left; right
          have hAeq : L ∩ S_A = {p} := (M.eq_of_subset_of_rk_eq (simple_isFlat_singleton M hS p)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpL, hpA⟩))
            (by rw [simple_rk_singleton M hS p, r1])).symm
          have hsub : L ⊆ S_B := fun x hx => by
            rcases Finset.mem_union.mp (hF_rec L ▸ hx) with h1 | h2
            · rw [hAeq] at h1; rw [Finset.mem_singleton.mp h1]; exact hpB
            · exact (Finset.mem_inter.mp h2).2
          exact ⟨hL, hsub, hrL, hpL⟩
      · simp only [hpL, ↓reduceIte, add_zero] at hrk
        have hcases : (M.rk (L ∩ S_A) = 2 ∧ M.rk (L ∩ S_B) = 0) ∨
            (M.rk (L ∩ S_A) = 0 ∧ M.rk (L ∩ S_B) = 2) ∨
            (M.rk (L ∩ S_A) = 1 ∧ M.rk (L ∩ S_B) = 1) := by omega
        rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
        · left; left; right
          have hBeq : L ∩ S_B = ∅ := (simple_rk_eq_zero_iff M hS hFB).mp r2
          have hsub : L ⊆ S_A := fun x hx => by
            rcases Finset.mem_union.mp (hF_rec L ▸ hx) with h1 | h2
            · exact (Finset.mem_inter.mp h1).2
            · rw [hBeq] at h2; simp at h2
          exact ⟨hL, hsub, hrL, hpL⟩
        · left; right
          have hAeq : L ∩ S_A = ∅ := (simple_rk_eq_zero_iff M hS hFA).mp r1
          have hsub : L ⊆ S_B := fun x hx => by
            rcases Finset.mem_union.mp (hF_rec L ▸ hx) with h1 | h2
            · rw [hAeq] at h1; simp at h1
            · exact (Finset.mem_inter.mp h2).2
          exact ⟨hL, hsub, hrL, hpL⟩
        · right
          obtain ⟨x, hx⟩ := (simple_rk_eq_one_iff M hS hFA).mp r1
          obtain ⟨y, hy⟩ := (simple_rk_eq_one_iff M hS hFB).mp r2
          have hxin := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
          have hyin := Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)
          have hxp : x ≠ p := fun h => hpL (h ▸ hxin.1)
          have hyp : y ≠ p := fun h => hpL (h ▸ hyin.1)
          exact ⟨(x, y), ⟨⟨hxp, hxin.2⟩, ⟨hyp, hyin.2⟩⟩, by rw [← hx, ← hy, hF_rec L]⟩
    · rintro ((((⟨hL, _, hrL, _⟩ | ⟨hL, _, hrL, _⟩) | ⟨hL, _, hrL, _⟩) | ⟨hL, _, hrL, _⟩) |
        ⟨⟨x, y⟩, ⟨⟨hxp, hxA⟩, ⟨hyp, hyB⟩⟩, rfl⟩)
      · exact ⟨hL, hrL⟩
      · exact ⟨hL, hrL⟩
      · exact ⟨hL, hrL⟩
      · exact ⟨hL, hrL⟩
      · have h := hbwd {x} {y} (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
        have hrk := h.2.2.2
        simp only [Finset.mem_singleton, hxp.symm, ↓reduceIte, add_zero,
          simple_rk_singleton M hS x, simple_rk_singleton M hS y] at hrk
        exact ⟨h.1, by omega⟩
  have hd1 : Disjoint DA DB := Finset.disjoint_left.mpr fun L h1 h2 => by
    have ha := Finset.mem_filter.mp h1; have hb := Finset.mem_filter.mp h2
    have hsub : L ⊆ {p} := hi ▸ Finset.subset_inter ha.2.1 hb.2.1
    have := M.rk_mono hsub; rw [simple_rk_singleton M hS p] at this; omega
  have hd2 : Disjoint (DA ∪ DB) RA := Finset.disjoint_left.mpr fun L h1 h2 => by
    have hpnot := (Finset.mem_filter.mp h2).2.2.2
    rcases Finset.mem_union.mp h1 with hA | hB
    · exact hpnot (Finset.mem_filter.mp hA).2.2.2
    · exact hpnot (Finset.mem_filter.mp hB).2.2.2
  have hd3 : Disjoint (DA ∪ DB ∪ RA) RB := Finset.disjoint_left.mpr fun L h1 h2 => by
    have hb := Finset.mem_filter.mp h2
    rcases Finset.mem_union.mp h1 with hAB | hRA
    · rcases Finset.mem_union.mp hAB with hA | hB
      · exact hb.2.2.2 (Finset.mem_filter.mp hA).2.2.2
      · exact hb.2.2.2 (Finset.mem_filter.mp hB).2.2.2
    · have ha := Finset.mem_filter.mp hRA
      have hsub : L ⊆ {p} := hi ▸ Finset.subset_inter ha.2.1 hb.2.1
      have := M.rk_mono hsub; rw [simple_rk_singleton M hS p] at this; omega
  have hd4 : Disjoint (DA ∪ DB ∪ RA ∪ RB) L_cross := Finset.disjoint_left.mpr fun L h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨⟨x, y⟩, hm, rfl⟩
    have hpm := Finset.mem_product.mp hm
    have hx := Finset.mem_erase.mp hpm.1; have hy := Finset.mem_erase.mp hpm.2
    have hxyA : ¬ (({x} : Finset α) ∪ {y} ⊆ S_A) := fun hsub =>
      hy.1 (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr
        ⟨hsub (Finset.mem_union_right {x} (Finset.mem_singleton_self y)), hy.2⟩))
    have hxyB : ¬ (({x} : Finset α) ∪ {y} ⊆ S_B) := fun hsub =>
      hx.1 (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr
        ⟨hx.2, hsub (Finset.mem_union_left {y} (Finset.mem_singleton_self x))⟩))
    rcases Finset.mem_union.mp h1 with h123 | hRB
    · rcases Finset.mem_union.mp h123 with h12 | hRA
      · rcases Finset.mem_union.mp h12 with hDA | hDB
        · exact hxyA (Finset.mem_filter.mp hDA).2.1
        · exact hxyB (Finset.mem_filter.mp hDB).2.1
      · exact hxyA (Finset.mem_filter.mp hRA).2.1
    · exact hxyB (Finset.mem_filter.mp hRB).2.1
  have hiCross : Set.InjOn (fun q : α × α => ({q.1} : Finset α) ∪ {q.2})
      ((S_A.erase p ×ˢ S_B.erase p : Finset (α × α)) : Set (α × α)) :=
    fun ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have hx1 := Finset.mem_erase.mp hm1.1; have hy1 := Finset.mem_erase.mp hm1.2
      have hx2 := Finset.mem_erase.mp hm2.1; have hy2 := Finset.mem_erase.mp hm2.2
      have hu1 := hbwd {x1} {y1} (simple_isFlat_singleton M hS x1) (Finset.singleton_subset_iff.mpr hx1.2)
        (simple_isFlat_singleton M hS y1) (Finset.singleton_subset_iff.mpr hy1.2) (by simp [hx1.1.symm, hy1.1.symm])
      have hu2 := hbwd {x2} {y2} (simple_isFlat_singleton M hS x2) (Finset.singleton_subset_iff.mpr hx2.2)
        (simple_isFlat_singleton M hS y2) (Finset.singleton_subset_iff.mpr hy2.2) (by simp [hx2.1.symm, hy2.1.symm])
      exact Prod.ext (Finset.singleton_injective (by rw [← hu1.2.1, ← hu2.2.1, heq]))
        (Finset.singleton_injective (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq]))
  exact ⟨hL2, hd1, hd2, hd3, hd4, hiCross⟩

/-- For every line `L ⊆ S_A` through `p` (`L ∈ parD M S_A p`), `d₄(L) - d₃(L) = 0`. -/
private lemma parConn_diff_DA_zero (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    ∀ L ∈ parD M S_A p,
      ((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
      ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ) = 0 := by
  intro L hL
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  have hbwd := (parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi).2
  have hH4 := (parConn_classify_H4 M hS hr hSA hSB hrA hrB hu hi).1
  have hP3 := (parConn_classify_P3 M hS hr hSA hSB hrA hrB hu hi).1
  have hl := Finset.mem_filter.mp hL
  have hLf : M.IsFlat L := (M.mem_flats_iff).mp hl.1
  let DB := parD M S_B p
  have hH_L : M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H) =
      insert (L ∪ S_B) (DB.image (fun LB' => S_A ∪ LB')) := by
    ext H
    rw [show (H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)) ↔
      H ∈ M.flats.filter (fun H => M.rk H = 4) ∧ L ⊆ H by simp [and_assoc]]
    rw [hH4, Finset.mem_union, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨(hA | hB) | hRR, hsub⟩
      · left
        rcases Finset.mem_image.mp hA with ⟨L', hL', rfl⟩
        have hl' := Finset.mem_filter.mp hL'
        have hsub' : L ∪ {p} ⊆ L' ∪ S_B := by
          rwa [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hl.2.2.2)]
        have hLL' : L ⊆ L' := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 (simple_isFlat_singleton M hS p) (Finset.singleton_subset_iff.mpr hpB)
          (by simp [hl.2.2.2]) ((M.mem_flats_iff).mp hl'.1) hl'.2.1 hSB Finset.Subset.rfl
          (by simp [hl'.2.2.2, hpB])).mp hsub').1
        rw [M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2.2.1, hl'.2.2.1])]
      · exact Or.inr hB
      · exfalso
        rcases Finset.mem_image.mp hRR with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        rcases Finset.mem_union.mp (hsub hl.2.2.2) with hp1 | hp2
        · exact (Finset.mem_filter.mp hpm.1).2.2.2 hp1
        · exact (Finset.mem_filter.mp hpm.2).2.2.2 hp2
    · rintro (rfl | hB)
      · exact ⟨Or.inl (Or.inl (Finset.mem_image.mpr ⟨L, hL, rfl⟩)), Finset.subset_union_left⟩
      · rcases Finset.mem_image.mp hB with ⟨LB', _, rfl⟩
        exact ⟨Or.inl (Or.inr hB), hl.2.1.trans Finset.subset_union_left⟩
  have hP_L : M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P) =
      insert S_A (DB.image (fun LB' => L ∪ LB')) := by
    ext P
    rw [show (P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)) ↔
      P ∈ M.flats.filter (fun P => M.rk P = 3) ∧ L ⊆ P by simp [and_assoc]]
    rw [hP3]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(((hPA | hPB) | hDD) | hRy) | hxR, hsub⟩
      · exact Or.inl hPA
      · exfalso
        rw [hPB] at hsub
        have hLsub : L ⊆ {p} := hi ▸ Finset.subset_inter hl.2.1 hsub
        have := M.rk_mono hLsub; rw [simple_rk_singleton M hS p, hl.2.2.1] at this; omega
      · right
        rcases Finset.mem_image.mp hDD with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        have hsub' : L ∪ {p} ⊆ LA' ∪ LB' := by
          rwa [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hl.2.2.2)]
        have hLL' : L ⊆ LA' := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 (simple_isFlat_singleton M hS p) (Finset.singleton_subset_iff.mpr hpB)
          (by simp [hl.2.2.2]) ((M.mem_flats_iff).mp ha.1) ha.2.1 ((M.mem_flats_iff).mp hb.1) hb.2.1
          (by simp [ha.2.2.2, hb.2.2.2])).mp hsub').1
        rw [M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2.2.1, ha.2.2.1])]
        exact Finset.mem_image.mpr ⟨LB', hpm.2, rfl⟩
      · exfalso
        rcases Finset.mem_image.mp hRy with ⟨⟨LA', y⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        rcases Finset.mem_union.mp (hsub hl.2.2.2) with h1 | h2
        · exact (Finset.mem_filter.mp hpm.1).2.2.2 h1
        · exact (Finset.mem_erase.mp hpm.2).1 (Finset.mem_singleton.mp h2).symm
      · exfalso
        rcases Finset.mem_image.mp hxR with ⟨⟨x, LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        rcases Finset.mem_union.mp (hsub hl.2.2.2) with h1 | h2
        · exact (Finset.mem_erase.mp hpm.1).1 (Finset.mem_singleton.mp h1).symm
        · exact (Finset.mem_filter.mp hpm.2).2.2.2 h2
    · rintro (rfl | himg)
      · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl rfl))), hl.2.1⟩
      · rcases Finset.mem_image.mp himg with ⟨LB', hLB', rfl⟩
        exact ⟨Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(L, LB'), Finset.mem_product.mpr ⟨hL, hLB'⟩, rfl⟩))),
          Finset.subset_union_left⟩
  have hnot1 : L ∪ S_B ∉ DB.image (fun LB' => S_A ∪ LB') := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨LB', hLB', heq⟩
    have hlb := Finset.mem_filter.mp hLB'
    have hu1 := hbwd L S_B hLf hl.2.1 hSB Finset.Subset.rfl (by simp [hl.2.2.2, hpB])
    have hu2 := hbwd S_A LB' hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hlb.1) hlb.2.1 (by simp [hpA, hlb.2.2.2])
    have hEq : L = S_A := hu1.2.1.symm.trans (by rw [← heq]; exact hu2.2.1)
    have h2' := hl.2.2.1; rw [hEq, hrA] at h2'; omega
  have hnot2 : S_A ∉ DB.image (fun LB' => L ∪ LB') := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨LB', hLB', heq⟩
    have hlb := Finset.mem_filter.mp hLB'
    have hu1 := hbwd L LB' hLf hl.2.1 ((M.mem_flats_iff).mp hlb.1) hlb.2.1 (by simp [hl.2.2.2, hlb.2.2.2])
    have hEq : L = S_A := by rw [← hu1.2.1, heq, Finset.inter_self]
    have h2' := hl.2.2.1; rw [hEq, hrA] at h2'; omega
  have hi1 : Set.InjOn (fun LB' => S_A ∪ LB') ((DB : Finset (Finset α)) : Set (Finset α)) :=
    fun B1 h1 B2 h2 heq => by
      dsimp only at heq
      have hb1 := Finset.mem_filter.mp h1; have hb2 := Finset.mem_filter.mp h2
      have hu1 := hbwd S_A B1 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hpA, hb1.2.2.2])
      have hu2 := hbwd S_A B2 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hpA, hb2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  have hi2 : Set.InjOn (fun LB' => L ∪ LB') ((DB : Finset (Finset α)) : Set (Finset α)) :=
    fun B1 h1 B2 h2 heq => by
      dsimp only at heq
      have hb1 := Finset.mem_filter.mp h1; have hb2 := Finset.mem_filter.mp h2
      have hu1 := hbwd L B1 hLf hl.2.1 ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hl.2.2.2, hb1.2.2.2])
      have hu2 := hbwd L B2 hLf hl.2.1 ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hl.2.2.2, hb2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  rw [hH_L, hP_L, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
    Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2]
  ring

/-- For every line `L ⊆ S_A` missing `p` (`L ∈ parR M S_A p`),
`d₄(L) - d₃(L) = d_B + r_B - |S_B|`. -/
private lemma parConn_diff_RA_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    ∀ L ∈ parR M S_A p,
      ((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
      ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ) =
        (((parD M S_B p).card + (parR M S_B p).card : ℕ) : ℤ) - (S_B.card : ℤ) := by
  intro L hL
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  have hbwd := (parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi).2
  have hH4 := (parConn_classify_H4 M hS hr hSA hSB hrA hrB hu hi).1
  have hP3 := (parConn_classify_P3 M hS hr hSA hSB hrA hrB hu hi).1
  have hl := Finset.mem_filter.mp hL
  have hLf : M.IsFlat L := (M.mem_flats_iff).mp hl.1
  have hempFlat : M.IsFlat ∅ := by rw [← M.botFlat_eq_empty_of_isSimple hS]; exact M.isFlat_botFlat
  let DB := parD M S_B p
  let RB := parR M S_B p
  have hH_L : M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H) =
      DB.image (fun LB' => S_A ∪ LB') ∪ RB.image (fun LB' => L ∪ LB') := by
    ext H
    rw [show (H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)) ↔
      H ∈ M.flats.filter (fun H => M.rk H = 4) ∧ L ⊆ H by simp [and_assoc]]
    rw [hH4, Finset.mem_union, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨(hA | hB) | hRR, hsub⟩
      · exfalso
        rcases Finset.mem_image.mp hA with ⟨LA', hLA', rfl⟩
        have hla := Finset.mem_filter.mp hLA'
        have hsub' : L ∪ ∅ ⊆ LA' ∪ S_B := by rwa [Finset.union_empty]
        have hLL' : L ⊆ LA' := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 hempFlat (Finset.empty_subset _) (by simp [hl.2.2.2])
          ((M.mem_flats_iff).mp hla.1) hla.2.1 hSB Finset.Subset.rfl
          (by simp [hla.2.2.2, hpB])).mp hsub').1
        have heq := M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2.2.1, hla.2.2.1])
        exact hl.2.2.2 (heq.symm ▸ hla.2.2.2)
      · exact Or.inl hB
      · right
        rcases Finset.mem_image.mp hRR with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        have hsub' : L ∪ ∅ ⊆ LA' ∪ LB' := by rwa [Finset.union_empty]
        have hLL' : L ⊆ LA' := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 hempFlat (Finset.empty_subset _) (by simp [hl.2.2.2])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 ((M.mem_flats_iff).mp hb.1) hb.2.1
          (by simp [ha.2.2.2, hb.2.2.2])).mp hsub').1
        rw [M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2.2.1, ha.2.2.1])]
        exact Finset.mem_image.mpr ⟨LB', hpm.2, rfl⟩
    · rintro (hB | himg)
      · rcases Finset.mem_image.mp hB with ⟨LB', _, rfl⟩
        exact ⟨Or.inl (Or.inr hB), hl.2.1.trans Finset.subset_union_left⟩
      · rcases Finset.mem_image.mp himg with ⟨LB', hLB', rfl⟩
        exact ⟨Or.inr (Finset.mem_image.mpr ⟨(L, LB'), Finset.mem_product.mpr ⟨hL, hLB'⟩, rfl⟩),
          Finset.subset_union_left⟩
  have hP_L : M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P) =
      insert S_A ((S_B.erase p).image (fun y => L ∪ {y})) := by
    ext P
    rw [show (P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)) ↔
      P ∈ M.flats.filter (fun P => M.rk P = 3) ∧ L ⊆ P by simp [and_assoc]]
    rw [hP3]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(((hPA | hPB) | hDD) | hRy) | hxR, hsub⟩
      · exact Or.inl hPA
      · exfalso
        rw [hPB] at hsub
        have hLsub : L ⊆ {p} := hi ▸ Finset.subset_inter hl.2.1 hsub
        have := M.rk_mono hLsub; rw [simple_rk_singleton M hS p, hl.2.2.1] at this; omega
      · exfalso
        rcases Finset.mem_image.mp hDD with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        have hsub' : L ∪ ∅ ⊆ LA' ∪ LB' := by rwa [Finset.union_empty]
        have hLL' : L ⊆ LA' := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 hempFlat (Finset.empty_subset _) (by simp [hl.2.2.2])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 ((M.mem_flats_iff).mp hb.1) hb.2.1
          (by simp [ha.2.2.2, hb.2.2.2])).mp hsub').1
        exact hl.2.2.2 ((M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2.2.1, ha.2.2.1])).symm ▸ ha.2.2.2)
      · right
        rcases Finset.mem_image.mp hRy with ⟨⟨LA', y⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1
        have hy := Finset.mem_erase.mp hpm.2
        have hsub' : L ∪ ∅ ⊆ LA' ∪ {y} := by rwa [Finset.union_empty]
        have hLL' : L ⊆ LA' := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 hempFlat (Finset.empty_subset _) (by simp [hl.2.2.2])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 (simple_isFlat_singleton M hS y)
          (Finset.singleton_subset_iff.mpr hy.2) (by simp [ha.2.2.2, hy.1.symm])).mp hsub').1
        rw [M.eq_of_subset_of_rk_eq hLf hLL' (by rw [hl.2.2.1, ha.2.2.1])]
        exact Finset.mem_image.mpr ⟨y, hpm.2, rfl⟩
      · exfalso
        rcases Finset.mem_image.mp hxR with ⟨⟨x, LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have hb := Finset.mem_filter.mp hpm.2
        have hx := Finset.mem_erase.mp hpm.1
        have hsub' : L ∪ ∅ ⊆ {x} ∪ LB' := by rwa [Finset.union_empty]
        have hLx : L ⊆ {x} := ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          hLf hl.2.1 hempFlat (Finset.empty_subset _) (by simp [hl.2.2.2])
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hx.2)
          ((M.mem_flats_iff).mp hb.1) hb.2.1 (by simp [hx.1.symm, hb.2.2.2])).mp hsub').1
        have := M.rk_mono hLx; rw [simple_rk_singleton M hS x, hl.2.2.1] at this; omega
    · rintro (rfl | himg)
      · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl rfl))), hl.2.1⟩
      · rcases Finset.mem_image.mp himg with ⟨y, hy, rfl⟩
        exact ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨(L, y), Finset.mem_product.mpr ⟨hL, hy⟩, rfl⟩)),
          Finset.subset_union_left⟩
  have hdH : Disjoint (DB.image (fun LB' => S_A ∪ LB')) (RB.image (fun LB' => L ∪ LB')) :=
    Finset.disjoint_left.mpr fun H h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨LB', hLB', heq⟩
      have hpnot : p ∉ L ∪ LB' := fun h => by
        rcases Finset.mem_union.mp h with h | h
        · exact hl.2.2.2 h
        · exact (Finset.mem_filter.mp hLB').2.2.2 h
      exact hpnot (heq ▸ Finset.mem_union_left _ hpA)
  have hnotP : S_A ∉ (S_B.erase p).image (fun y => L ∪ {y}) := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨y, hy, heq⟩
    have hpnot : p ∉ L ∪ {y} := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact hl.2.2.2 h
      · exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp h).symm
    exact hpnot (heq.symm ▸ hpA)
  have hi1 : Set.InjOn (fun LB' => S_A ∪ LB') ((DB : Finset (Finset α)) : Set (Finset α)) :=
    fun B1 h1 B2 h2 heq => by
      dsimp only at heq
      have hb1 := Finset.mem_filter.mp h1; have hb2 := Finset.mem_filter.mp h2
      have hu1 := hbwd S_A B1 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hpA, hb1.2.2.2])
      have hu2 := hbwd S_A B2 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hpA, hb2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  have hi2 : Set.InjOn (fun LB' => L ∪ LB') ((RB : Finset (Finset α)) : Set (Finset α)) :=
    fun B1 h1 B2 h2 heq => by
      dsimp only at heq
      have hb1 := Finset.mem_filter.mp h1; have hb2 := Finset.mem_filter.mp h2
      have hu1 := hbwd L B1 hLf hl.2.1 ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hl.2.2.2, hb1.2.2.2])
      have hu2 := hbwd L B2 hLf hl.2.1 ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hl.2.2.2, hb2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  have hi3 : Set.InjOn (fun y => L ∪ {y}) ((S_B.erase p : Finset α) : Set α) :=
    fun y1 h1 y2 h2 heq => by
      dsimp only at heq
      have hy1 := Finset.mem_erase.mp h1; have hy2 := Finset.mem_erase.mp h2
      have hu1 := hbwd L {y1} hLf hl.2.1 (simple_isFlat_singleton M hS y1)
        (Finset.singleton_subset_iff.mpr hy1.2) (by simp [hl.2.2.2, hy1.1.symm])
      have hu2 := hbwd L {y2} hLf hl.2.1 (simple_isFlat_singleton M hS y2)
        (Finset.singleton_subset_iff.mpr hy2.2) (by simp [hl.2.2.2, hy2.1.symm])
      exact Finset.singleton_injective (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
  have hBsub : (S_B.erase p).card + 1 = S_B.card := Finset.card_erase_add_one hpB
  rw [hH_L, hP_L, Finset.card_union_of_disjoint hdH, Finset.card_insert_of_notMem hnotP,
    Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2, Finset.card_image_of_injOn hi3]
  dsimp only [DB, RB]
  omega

/-- For every cross-line `{x} ∪ {y}` (`x ∈ S_A \ {p}, y ∈ S_B \ {p}`),
`d₄({x} ∪ {y}) - d₃({x} ∪ {y}) = (r_A(x) - 1) * (r_B(y) - 1)`. -/
private lemma parConn_diff_cross_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    ∀ x ∈ S_A.erase p, ∀ y ∈ S_B.erase p,
      ((M.flats.filter (fun H => M.rk H = 4 ∧ ({x} : Finset α) ∪ {y} ⊆ H)).card : ℤ) -
      ((M.flats.filter (fun P => M.rk P = 3 ∧ ({x} : Finset α) ∪ {y} ⊆ P)).card : ℤ) =
        ((((parR M S_A p).filter (fun L => x ∈ L)).card - 1 : ℕ) : ℤ) *
        ((((parR M S_B p).filter (fun L => y ∈ L)).card - 1 : ℕ) : ℤ) := by
  intro x hx y hy
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  have hbwd := (parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi).2
  have hH4 := (parConn_classify_H4 M hS hr hSA hSB hrA hrB hu hi).1
  have hP3 := (parConn_classify_P3 M hS hr hSA hSB hrA hrB hu hi).1
  obtain ⟨_, _, hrAx1, hdAx1, _⟩ := rank3_flat_parConn_stats M hS hSA hrA hpA
  obtain ⟨_, _, hrBy1, hdBy1, _⟩ := rank3_flat_parConn_stats M hS hSB hrB hpB
  have hxp := (Finset.mem_erase.mp hx).1; have hxA := (Finset.mem_erase.mp hx).2
  have hyp := (Finset.mem_erase.mp hy).1; have hyB := (Finset.mem_erase.mp hy).2
  let DAx := (parD M S_A p).filter (fun L => x ∈ L)
  let DBy := (parD M S_B p).filter (fun L => y ∈ L)
  let RAx := (parR M S_A p).filter (fun L => x ∈ L)
  let RBy := (parR M S_B p).filter (fun L => y ∈ L)
  have hDAx1 : DAx.card = 1 := hdAx1 x hx
  have hDBy1 : DBy.card = 1 := hdBy1 y hy
  have hRAx1 : 1 ≤ RAx.card := hrAx1 x hx
  have hRBy1 : 1 ≤ RBy.card := hrBy1 y hy
  have hH_xy : M.flats.filter (fun H => M.rk H = 4 ∧ ({x} : Finset α) ∪ {y} ⊆ H) =
      DAx.image (fun L => L ∪ S_B) ∪ DBy.image (fun L => S_A ∪ L) ∪
      (RAx ×ˢ RBy).image (fun q => q.1 ∪ q.2) := by
    ext H
    rw [show (H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ ({x} : Finset α) ∪ {y} ⊆ H)) ↔
      H ∈ M.flats.filter (fun H => M.rk H = 4) ∧ ({x} : Finset α) ∪ {y} ⊆ H by
      simp only [Finset.mem_filter, and_assoc]]
    rw [hH4, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨(hA | hB) | hRR, hsub⟩
      · left; left
        rcases Finset.mem_image.mp hA with ⟨LA', hLA', rfl⟩
        have ha := Finset.mem_filter.mp hLA'
        have hxLA : x ∈ LA' := Finset.singleton_subset_iff.mp ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 hSB Finset.Subset.rfl (by simp [ha.2.2.2, hpB])).mp hsub).1
        exact Finset.mem_image.mpr ⟨LA', Finset.mem_filter.mpr ⟨hLA', hxLA⟩, rfl⟩
      · left; right
        rcases Finset.mem_image.mp hB with ⟨LB', hLB', rfl⟩
        have hb := Finset.mem_filter.mp hLB'
        have hyLB : y ∈ LB' := Finset.singleton_subset_iff.mp ((parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
          hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb.1) hb.2.1 (by simp [hpA, hb.2.2.2])).mp hsub).2
        exact Finset.mem_image.mpr ⟨LB', Finset.mem_filter.mpr ⟨hLB', hyLB⟩, rfl⟩
      · right
        rcases Finset.mem_image.mp hRR with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        have hxy := (parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 ((M.mem_flats_iff).mp hb.1) hb.2.1
          (by simp [ha.2.2.2, hb.2.2.2])).mp hsub
        exact Finset.mem_image.mpr ⟨(LA', LB'), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hpm.1, Finset.singleton_subset_iff.mp hxy.1⟩,
           Finset.mem_filter.mpr ⟨hpm.2, Finset.singleton_subset_iff.mp hxy.2⟩⟩, rfl⟩
    · rintro ((hA | hB) | hRR)
      · rcases Finset.mem_image.mp hA with ⟨LA', hLA', rfl⟩
        have h := Finset.mem_filter.mp hLA'
        exact ⟨Or.inl (Or.inl (Finset.mem_image.mpr ⟨LA', h.1, rfl⟩)),
          Finset.union_subset_union (Finset.singleton_subset_iff.mpr h.2) (Finset.singleton_subset_iff.mpr hyB)⟩
      · rcases Finset.mem_image.mp hB with ⟨LB', hLB', rfl⟩
        have h := Finset.mem_filter.mp hLB'
        exact ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨LB', h.1, rfl⟩)),
          Finset.union_subset_union (Finset.singleton_subset_iff.mpr hxA) (Finset.singleton_subset_iff.mpr h.2)⟩
      · rcases Finset.mem_image.mp hRR with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        exact ⟨Or.inr (Finset.mem_image.mpr ⟨(LA', LB'), Finset.mem_product.mpr ⟨ha.1, hb.1⟩, rfl⟩),
          Finset.union_subset_union (Finset.singleton_subset_iff.mpr ha.2) (Finset.singleton_subset_iff.mpr hb.2)⟩
  have hP_xy : M.flats.filter (fun P => M.rk P = 3 ∧ ({x} : Finset α) ∪ {y} ⊆ P) =
      (DAx ×ˢ DBy).image (fun q => q.1 ∪ q.2) ∪
      RAx.image (fun L => L ∪ {y}) ∪
      RBy.image (fun L => {x} ∪ L) := by
    ext P
    rw [show (P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ ({x} : Finset α) ∪ {y} ⊆ P)) ↔
      P ∈ M.flats.filter (fun P => M.rk P = 3) ∧ ({x} : Finset α) ∪ {y} ⊆ P by
      simp only [Finset.mem_filter, and_assoc]]
    rw [hP3]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(((hPA | hPB) | hDD) | hRy) | hxR, hsub⟩
      · exfalso
        rw [hPA] at hsub
        have hyA : y ∈ S_A := hsub (Finset.mem_union_right {x} (Finset.mem_singleton_self y))
        exact hyp (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hyA, hyB⟩))
      · exfalso
        rw [hPB] at hsub
        have hxB : x ∈ S_B := hsub (Finset.mem_union_left {y} (Finset.mem_singleton_self x))
        exact hxp (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩))
      · left; left
        rcases Finset.mem_image.mp hDD with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        have hxy := (parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 ((M.mem_flats_iff).mp hb.1) hb.2.1
          (by simp [ha.2.2.2, hb.2.2.2])).mp hsub
        exact Finset.mem_image.mpr ⟨(LA', LB'), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hpm.1, Finset.singleton_subset_iff.mp hxy.1⟩,
           Finset.mem_filter.mpr ⟨hpm.2, Finset.singleton_subset_iff.mp hxy.2⟩⟩, rfl⟩
      · left; right
        rcases Finset.mem_image.mp hRy with ⟨⟨LA', y'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hy' := Finset.mem_erase.mp hpm.2
        have hxy := (parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
          ((M.mem_flats_iff).mp ha.1) ha.2.1 (simple_isFlat_singleton M hS y')
          (Finset.singleton_subset_iff.mpr hy'.2) (by simp [ha.2.2.2, hy'.1.symm])).mp hsub
        have hyy' : y = y' := Finset.mem_singleton.mp (Finset.singleton_subset_iff.mp hxy.2)
        subst hyy'
        exact Finset.mem_image.mpr ⟨LA', Finset.mem_filter.mpr ⟨hpm.1, Finset.singleton_subset_iff.mp hxy.1⟩, rfl⟩
      · right
        rcases Finset.mem_image.mp hxR with ⟨⟨x', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have hx' := Finset.mem_erase.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        have hxy := (parConn_sub_reconstruct M hS hr hSA hSB hrA hrB hu hi
          (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
          (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [hxp.symm, hyp.symm])
          (simple_isFlat_singleton M hS x') (Finset.singleton_subset_iff.mpr hx'.2)
          ((M.mem_flats_iff).mp hb.1) hb.2.1 (by simp [hx'.1.symm, hb.2.2.2])).mp hsub
        have hxx' : x = x' := Finset.mem_singleton.mp (Finset.singleton_subset_iff.mp hxy.1)
        subst hxx'
        exact Finset.mem_image.mpr ⟨LB', Finset.mem_filter.mpr ⟨hpm.2, Finset.singleton_subset_iff.mp hxy.2⟩, rfl⟩
    · rintro ((hDD | hRy) | hxR)
      · rcases Finset.mem_image.mp hDD with ⟨⟨LA', LB'⟩, hm, rfl⟩
        have hpm := Finset.mem_product.mp hm
        have ha := Finset.mem_filter.mp hpm.1; have hb := Finset.mem_filter.mp hpm.2
        exact ⟨Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(LA', LB'), Finset.mem_product.mpr ⟨ha.1, hb.1⟩, rfl⟩))),
          Finset.union_subset_union (Finset.singleton_subset_iff.mpr ha.2) (Finset.singleton_subset_iff.mpr hb.2)⟩
      · rcases Finset.mem_image.mp hRy with ⟨LA', hLA', rfl⟩
        have ha := Finset.mem_filter.mp hLA'
        exact ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨(LA', y), Finset.mem_product.mpr ⟨ha.1, hy⟩, rfl⟩)),
          Finset.union_subset_union (Finset.singleton_subset_iff.mpr ha.2) Finset.Subset.rfl⟩
      · rcases Finset.mem_image.mp hxR with ⟨LB', hLB', rfl⟩
        have hb := Finset.mem_filter.mp hLB'
        exact ⟨Or.inr (Finset.mem_image.mpr ⟨(x, LB'), Finset.mem_product.mpr ⟨hx, hb.1⟩, rfl⟩),
          Finset.union_subset_union Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hb.2)⟩
  have hdH1 : Disjoint (DAx.image (fun L => L ∪ S_B)) (DBy.image (fun L => S_A ∪ L)) :=
    Finset.disjoint_left.mpr fun H h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨A1, hA1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨B2, hB2, heq⟩
      have ha := Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1
      have hb := Finset.mem_filter.mp (Finset.mem_filter.mp hB2).1
      have hu1 := hbwd A1 S_B ((M.mem_flats_iff).mp ha.1) ha.2.1 hSB Finset.Subset.rfl (by simp [ha.2.2.2, hpB])
      have hu2 := hbwd S_A B2 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb.1) hb.2.1 (by simp [hpA, hb.2.2.2])
      have hEq : A1 = S_A := hu1.2.1.symm.trans (by rw [← heq]; exact hu2.2.1)
      have h2' := ha.2.2.1; rw [hEq, hrA] at h2'; omega
  have hdH2 : Disjoint (DAx.image (fun L => L ∪ S_B) ∪ DBy.image (fun L => S_A ∪ L))
      ((RAx ×ˢ RBy).image (fun q => q.1 ∪ q.2)) := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨⟨A2, B2⟩, hm, rfl⟩
    have hpm := Finset.mem_product.mp hm
    have hpnot : p ∉ A2 ∪ B2 := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpm.1).1).2.2.2 h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpm.2).1).2.2.2 h
    rcases Finset.mem_union.mp h1 with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨_, _, heq⟩; exact hpnot (heq ▸ Finset.mem_union_right _ hpB)
    · rcases Finset.mem_image.mp hB with ⟨_, _, heq⟩; exact hpnot (heq ▸ Finset.mem_union_left _ hpA)
  have hdP1 : Disjoint ((DAx ×ˢ DBy).image (fun q => q.1 ∪ q.2)) (RAx.image (fun L => L ∪ {y})) :=
    Finset.disjoint_left.mpr fun P h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨⟨A1, B1⟩, hm, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨A2, hA2, heq⟩
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm).1).1
      have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp hA2).1
      have hp1 : p ∈ A1 ∪ B1 := Finset.mem_union_left _ ha1.2.2.2
      rcases Finset.mem_union.mp (heq ▸ hp1) with h | h
      · exact ha2.2.2.2 h
      · exact hyp (Finset.mem_singleton.mp h).symm
  have hdP2 : Disjoint ((DAx ×ˢ DBy).image (fun q => q.1 ∪ q.2) ∪ RAx.image (fun L => L ∪ {y}))
      (RBy.image (fun L => {x} ∪ L)) := Finset.disjoint_left.mpr fun P h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨B2, hB2, rfl⟩
    have hb2 := Finset.mem_filter.mp (Finset.mem_filter.mp hB2).1
    have hu2 := hbwd {x} B2 (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
      ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hxp.symm, hb2.2.2.2])
    rcases Finset.mem_union.mp h1 with hDD | hRy
    · rcases Finset.mem_image.mp hDD with ⟨⟨A1, B1⟩, hm, heq⟩
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm).1).1
      have hp1 : p ∈ ({x} : Finset α) ∪ B2 := heq ▸ Finset.mem_union_left _ ha1.2.2.2
      rcases Finset.mem_union.mp hp1 with h | h
      · exact hxp (Finset.mem_singleton.mp h).symm
      · exact hb2.2.2.2 h
    · rcases Finset.mem_image.mp hRy with ⟨A1, hA1, heq⟩
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1
      have hu1 := hbwd A1 {y} ((M.mem_flats_iff).mp ha1.1) ha1.2.1
        (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [ha1.2.2.2, hyp.symm])
      have hEq : A1 = {x} := by rw [← hu1.2.1, heq, hu2.2.1]
      have h2' := ha1.2.2.1; rw [hEq, simple_rk_singleton M hS x] at h2'; omega
  have hiH1 : Set.InjOn (fun L => L ∪ S_B) ((DAx : Finset (Finset α)) : Set (Finset α)) :=
    fun A1 h1 A2 h2 heq => by
      dsimp only at heq
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have hu1 := hbwd A1 S_B ((M.mem_flats_iff).mp ha1.1) ha1.2.1 hSB Finset.Subset.rfl (by simp [ha1.2.2.2, hpB])
      have hu2 := hbwd A2 S_B ((M.mem_flats_iff).mp ha2.1) ha2.2.1 hSB Finset.Subset.rfl (by simp [ha2.2.2.2, hpB])
      rw [← hu1.2.1, ← hu2.2.1, heq]
  have hiH2 : Set.InjOn (fun L => S_A ∪ L) ((DBy : Finset (Finset α)) : Set (Finset α)) :=
    fun B1 h1 B2 h2 heq => by
      dsimp only at heq
      have hb1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have hb2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have hu1 := hbwd S_A B1 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hpA, hb1.2.2.2])
      have hu2 := hbwd S_A B2 hSA Finset.Subset.rfl ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hpA, hb2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  have hiH3 : Set.InjOn (fun q : Finset α × Finset α => q.1 ∪ q.2)
      ((RAx ×ˢ RBy : Finset (Finset α × Finset α)) : Set (Finset α × Finset α)) :=
    fun ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp hm1.1).1
      have hb1 := Finset.mem_filter.mp (Finset.mem_filter.mp hm1.2).1
      have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp hm2.1).1
      have hb2 := Finset.mem_filter.mp (Finset.mem_filter.mp hm2.2).1
      have hu1 := hbwd A1 B1 ((M.mem_flats_iff).mp ha1.1) ha1.2.1 ((M.mem_flats_iff).mp hb1.1) hb1.2.1
        (by simp [ha1.2.2.2, hb1.2.2.2])
      have hu2 := hbwd A2 B2 ((M.mem_flats_iff).mp ha2.1) ha2.2.1 ((M.mem_flats_iff).mp hb2.1) hb2.2.1
        (by simp [ha2.2.2.2, hb2.2.2.2])
      exact Prod.ext (by rw [← hu1.2.1, ← hu2.2.1, heq]) (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
  have hiP1 : Set.InjOn (fun q : Finset α × Finset α => q.1 ∪ q.2)
      ((DAx ×ˢ DBy : Finset (Finset α × Finset α)) : Set (Finset α × Finset α)) :=
    fun ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq => by
      dsimp only at heq
      have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp hm1.1).1
      have hb1 := Finset.mem_filter.mp (Finset.mem_filter.mp hm1.2).1
      have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp hm2.1).1
      have hb2 := Finset.mem_filter.mp (Finset.mem_filter.mp hm2.2).1
      have hu1 := hbwd A1 B1 ((M.mem_flats_iff).mp ha1.1) ha1.2.1 ((M.mem_flats_iff).mp hb1.1) hb1.2.1
        (by simp [ha1.2.2.2, hb1.2.2.2])
      have hu2 := hbwd A2 B2 ((M.mem_flats_iff).mp ha2.1) ha2.2.1 ((M.mem_flats_iff).mp hb2.1) hb2.2.1
        (by simp [ha2.2.2.2, hb2.2.2.2])
      exact Prod.ext (by rw [← hu1.2.1, ← hu2.2.1, heq]) (by rw [← hu1.2.2.1, ← hu2.2.2.1, heq])
  have hiP2 : Set.InjOn (fun L => L ∪ {y}) ((RAx : Finset (Finset α)) : Set (Finset α)) :=
    fun A1 h1 A2 h2 heq => by
      dsimp only at heq
      have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have ha2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have hu1 := hbwd A1 {y} ((M.mem_flats_iff).mp ha1.1) ha1.2.1
        (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [ha1.2.2.2, hyp.symm])
      have hu2 := hbwd A2 {y} ((M.mem_flats_iff).mp ha2.1) ha2.2.1
        (simple_isFlat_singleton M hS y) (Finset.singleton_subset_iff.mpr hyB) (by simp [ha2.2.2.2, hyp.symm])
      rw [← hu1.2.1, ← hu2.2.1, heq]
  have hiP3 : Set.InjOn (fun L => {x} ∪ L) ((RBy : Finset (Finset α)) : Set (Finset α)) :=
    fun B1 h1 B2 h2 heq => by
      dsimp only at heq
      have hb1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have hb2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have hu1 := hbwd {x} B1 (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
        ((M.mem_flats_iff).mp hb1.1) hb1.2.1 (by simp [hxp.symm, hb1.2.2.2])
      have hu2 := hbwd {x} B2 (simple_isFlat_singleton M hS x) (Finset.singleton_subset_iff.mpr hxA)
        ((M.mem_flats_iff).mp hb2.1) hb2.2.1 (by simp [hxp.symm, hb2.2.2.2])
      rw [← hu1.2.2.1, ← hu2.2.2.1, heq]
  rw [hH_xy, hP_xy, Finset.card_union_of_disjoint hdH2, Finset.card_union_of_disjoint hdH1,
    Finset.card_union_of_disjoint hdP2, Finset.card_union_of_disjoint hdP1,
    Finset.card_image_of_injOn hiH1, Finset.card_image_of_injOn hiH2,
    Finset.card_image_of_injOn hiH3, Finset.card_image_of_injOn hiP1,
    Finset.card_image_of_injOn hiP2, Finset.card_image_of_injOn hiP3,
    Finset.card_product, Finset.card_product, hDAx1, hDBy1]
  have hcastA : ((RAx.card - 1 : ℕ) : ℤ) = (RAx.card : ℤ) - 1 := by omega
  have hcastB : ((RBy.card - 1 : ℕ) : ℤ) = (RBy.card : ℤ) - 1 := by omega
  rw [hcastA, hcastB]
  push_cast; ring

/-- **Section 5.2 Case 1 (Parallel Connection):** If `M` is simple of rank 5 with two rank-3
flats `S_A, S_B` satisfying `S_A ∪ S_B = univ` and `S_A ∩ S_B = {p}`, then `0 ≤ Δ₅(M)`. -/
theorem simple_rank5_parallel_conn_disc_nonneg (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p}) :
    0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  have hpA : p ∈ S_A := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).1
  have hpB : p ∈ S_B := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self p)).2
  have hu' : S_B ∪ S_A = Finset.univ := by rw [Finset.union_comm]; exact hu
  have hi' : S_B ∩ S_A = {p} := by rw [Finset.inter_comm]; exact hi
  obtain ⟨hdA2, hrA1, _, _, hTA_bd⟩ := rank3_flat_parConn_stats M hS hSA hrA hpA
  obtain ⟨hdB2, hrB1, _, _, hTB_bd⟩ := rank3_flat_parConn_stats M hS hSB hrB hpB
  have hH_card := (parConn_classify_H4 M hS hr hSA hSB hrA hrB hu hi).2
  have hP_card := (parConn_classify_P3 M hS hr hSA hSB hrA hrB hu hi).2
  obtain ⟨hL2, hd1, hd2, hd3, hd4, hiCross⟩ := parConn_classify_L2 M hS hr hSA hSB hrA hrB hu hi
  have hdiff_DA := parConn_diff_DA_zero M hS hr hSA hSB hrA hrB hu hi
  have hdiff_DB := parConn_diff_DA_zero M hS hr hSB hSA hrB hrA hu' hi'
  have hdiff_RA := parConn_diff_RA_eq M hS hr hSA hSB hrA hrB hu hi
  have hdiff_RB := parConn_diff_RA_eq M hS hr hSB hSA hrB hrA hu' hi'
  have hdiff_cross := parConn_diff_cross_eq M hS hr hSA hSB hrA hrB hu hi
  set DA := parD M S_A p
  set RA := parR M S_A p
  set DB := parD M S_B p
  set RB := parR M S_B p
  set dA : ℕ := DA.card
  set rA : ℕ := RA.card
  set dB : ℕ := DB.card
  set rB : ℕ := RB.card
  set nA : ℕ := S_A.card
  set nB : ℕ := S_B.card
  set TA : ℕ := ∑ x ∈ S_A.erase p, ((RA.filter (fun L => x ∈ L)).card - 1)
  set TB : ℕ := ∑ y ∈ S_B.erase p, ((RB.filter (fun L => y ∈ L)).card - 1)
  have hnA_er : (S_A.erase p).card + 1 = nA := Finset.card_erase_add_one hpA
  have hnB_er : (S_B.erase p).card + 1 = nB := Finset.card_erase_add_one hpB
  have hz1 : M.zPoly.coeff 1 = (dA : ℤ) + (dB : ℤ) + (rA : ℤ) * (rB : ℤ) := by
    rw [simple_rank5_z1_eq M hS hr, hH_card]; push_cast; ring
  let diff : Finset α → ℤ := fun L =>
    ((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
    ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ)
  have hsum_L2 : ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), diff L =
      (rA : ℤ) * ((dB : ℤ) + (rB : ℤ) - (nB : ℤ)) +
      (rB : ℤ) * ((dA : ℤ) + (rA : ℤ) - (nA : ℤ)) + (TA : ℤ) * (TB : ℤ) := by
    rw [hL2, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_eq_zero hdiff_DA, Finset.sum_eq_zero hdiff_DB,
      Finset.sum_congr rfl hdiff_RA, Finset.sum_congr rfl hdiff_RB,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_image hiCross, Finset.sum_product]
    have hcross_eq :
        ∑ x ∈ S_A.erase p, ∑ y ∈ S_B.erase p, diff ({x} ∪ {y}) = (TA : ℤ) * (TB : ℤ) := by
      have h1 : ∀ x ∈ S_A.erase p,
          ∑ y ∈ S_B.erase p, diff ({x} ∪ {y}) =
            (((RA.filter (fun L => x ∈ L)).card - 1 : ℕ) : ℤ) * (TB : ℤ) := by
        intro x hx
        calc ∑ y ∈ S_B.erase p, diff ({x} ∪ {y})
              = ∑ y ∈ S_B.erase p, (((RA.filter (fun L => x ∈ L)).card - 1 : ℕ) : ℤ) *
                  (((RB.filter (fun L => y ∈ L)).card - 1 : ℕ) : ℤ) :=
                Finset.sum_congr rfl fun y hy => hdiff_cross x hx y hy
            _ = (((RA.filter (fun L => x ∈ L)).card - 1 : ℕ) : ℤ) * (TB : ℤ) := by
                rw [← Finset.mul_sum]; dsimp only [TB]; push_cast; rfl
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      dsimp only [TA]; push_cast; rfl
    rw [hcross_eq]; push_cast; ring
  have hz2 : M.zPoly.coeff 2 =
      2 + (dA : ℤ) * (dB : ℤ) + (rA : ℤ) * ((dB : ℤ) + (rB : ℤ) - 1) +
      (rB : ℤ) * ((dA : ℤ) + (rA : ℤ) - 1) + (TA : ℤ) * (TB : ℤ) := by
    have hbase := simple_rank5_z2_eq M hS hr
    change M.zPoly.coeff 2 = ((M.flats.filter (fun P => M.rk P = 3)).card : ℤ) +
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), diff L at hbase
    rw [hbase, hP_card, hsum_L2]
    have hcA : ((S_A.erase p).card : ℤ) = (nA : ℤ) - 1 := by omega
    have hcB : ((S_B.erase p).card : ℤ) = (nB : ℤ) - 1 := by omega
    push_cast; rw [hcA, hcB]; ring
  rw [hz1, hz2]
  have hTA_z : 2 * (TA : ℤ) ≤ (rA : ℤ) * ((rA : ℤ) - 1) := by
    have hcast : ((rA - 1 : ℕ) : ℤ) = (rA : ℤ) - 1 := by omega
    rw [← hcast]; exact_mod_cast hTA_bd
  have hTB_z : 2 * (TB : ℤ) ≤ (rB : ℤ) * ((rB : ℤ) - 1) := by
    have hcast : ((rB - 1 : ℕ) : ℤ) = (rB : ℤ) - 1 := by omega
    rw [← hcast]; exact_mod_cast hTB_bd
  have h4T : 4 * (TA : ℤ) * (TB : ℤ) ≤ (rA : ℤ) * ((rA : ℤ) - 1) * ((rB : ℤ) * ((rB : ℤ) - 1)) := by
    have h0A : 0 ≤ (TA : ℤ) := Nat.cast_nonneg _
    have h0B : 0 ≤ (TB : ℤ) := Nat.cast_nonneg _
    have h0rA : 0 ≤ (rA : ℤ) * ((rA : ℤ) - 1) := by
      have : (1 : ℤ) ≤ (rA : ℤ) := by exact_mod_cast hrA1
      nlinarith
    nlinarith
  by_cases hrA_eq1 : rA = 1
  · have hTA0 : (TA : ℤ) = 0 := by
      have : 2 * (TA : ℤ) ≤ 0 := by rw [hrA_eq1] at hTA_z; norm_num at hTA_z; exact hTA_z
      have : 0 ≤ (TA : ℤ) := Nat.cast_nonneg _
      omega
    rw [hrA_eq1, hTA0]
    have hid : ((dA : ℤ) + (dB : ℤ) + (1 : ℕ) * (rB : ℤ)) ^ 2 +
        2 * ((dA : ℤ) + (dB : ℤ) + (1 : ℕ) * (rB : ℤ)) + 5 -
        4 * (2 + (dA : ℤ) * (dB : ℤ) + (1 : ℕ) * ((dB : ℤ) + (rB : ℤ) - 1) +
          (rB : ℤ) * ((dA : ℤ) + (1 : ℕ) - 1) + 0 * (TB : ℤ)) =
        ((dB : ℤ) + (rB : ℤ) - 1 - (dA : ℤ)) ^ 2 := by push_cast; ring
    rw [hid]; exact sq_nonneg _
  · by_cases hrB_eq1 : rB = 1
    · have hTB0 : (TB : ℤ) = 0 := by
        have : 2 * (TB : ℤ) ≤ 0 := by rw [hrB_eq1] at hTB_z; norm_num at hTB_z; exact hTB_z
        have : 0 ≤ (TB : ℤ) := Nat.cast_nonneg _
        omega
      rw [hrB_eq1, hTB0]
      have hid : ((dA : ℤ) + (dB : ℤ) + (rA : ℤ) * (1 : ℕ)) ^ 2 +
          2 * ((dA : ℤ) + (dB : ℤ) + (rA : ℤ) * (1 : ℕ)) + 5 -
          4 * (2 + (dA : ℤ) * (dB : ℤ) + (rA : ℤ) * ((dB : ℤ) + (1 : ℕ) - 1) +
            (1 : ℕ) * ((dA : ℤ) + (rA : ℤ) - 1) + (TA : ℤ) * 0) =
          ((dA : ℤ) + (rA : ℤ) - 1 - (dB : ℤ)) ^ 2 := by push_cast; ring
      rw [hid]; exact sq_nonneg _
    · have hrA2 : (2 : ℤ) ≤ (rA : ℤ) := by exact_mod_cast (show 2 ≤ rA by omega)
      have hrB2 : (2 : ℤ) ≤ (rB : ℤ) := by exact_mod_cast (show 2 ≤ rB by omega)
      have hdA2z : (2 : ℤ) ≤ (dA : ℤ) := by exact_mod_cast hdA2
      have hdB2z : (2 : ℤ) ≤ (dB : ℤ) := by exact_mod_cast hdB2
      set u : ℤ := (rA : ℤ) - 2
      set v : ℤ := (rB : ℤ) - 2
      have hu0 : 0 ≤ u := by linarith
      have hv0 : 0 ≤ v := by linarith
      have hterm1 : 0 ≤ ((dA : ℤ) - (dB : ℤ)) ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ ((dA : ℤ) - 2) * (u * (v + 2) + 1) := mul_nonneg (by linarith) (by positivity)
      have hterm3 : 0 ≤ ((dB : ℤ) - 2) * (v * (u + 2) + 1) := mul_nonneg (by linarith) (by positivity)
      have hterm4 : 0 ≤ 9 + 10 * u + 10 * v + 2 * u ^ 2 + 2 * v ^ 2 + 9 * u * v +
          u ^ 2 * v + u * v ^ 2 := by positivity
      have hkey :
          ((dA : ℤ) + (dB : ℤ) + (rA : ℤ) * (rB : ℤ)) ^ 2 +
          2 * ((dA : ℤ) + (dB : ℤ) + (rA : ℤ) * (rB : ℤ)) + 5 -
          4 * (2 + (dA : ℤ) * (dB : ℤ) + (rA : ℤ) * ((dB : ℤ) + (rB : ℤ) - 1) +
            (rB : ℤ) * ((dA : ℤ) + (rA : ℤ) - 1)) -
          (rA : ℤ) * ((rA : ℤ) - 1) * ((rB : ℤ) * ((rB : ℤ) - 1)) =
          ((dA : ℤ) - (dB : ℤ)) ^ 2 +
          2 * ((dA : ℤ) - 2) * (u * (v + 2) + 1) +
          2 * ((dB : ℤ) - 2) * (v * (u + 2) + 1) +
          (9 + 10 * u + 10 * v + 2 * u ^ 2 + 2 * v ^ 2 + 9 * u * v +
            u ^ 2 * v + u * v ^ 2) := by
        dsimp only [u, v]; ring
      linarith

/-- In a parallel connection `S_A ⊕_p S_B` (`S_A ∩ S_B = {p}`) where `p` is not a coloop of `S_A`
or `S_B` (`rk (S_A \ {p}) = rk (S_B \ {p}) = 3`), every hyperplane `H` satisfies
`M.rk (H.erase p) = 4` (no hyperplane collapses when deleting `p`). -/
lemma parConn_hyp_survives_del (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {S_A S_B : Finset α} {p : α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hrA_er : M.rk (S_A.erase p) = 3) (hrB_er : M.rk (S_B.erase p) = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = {p})
    {H : Finset α} (hH : M.IsFlat H) (hrH : M.rk H = 4) :
    M.rk (H.erase p) = 4 := by
  by_cases hpH : p ∈ H
  · obtain ⟨hfwd, _⟩ := parConn_flat_iff M hS hr hSA hSB hrA hrB hu hi
    obtain ⟨hFA, hFB, hrk⟩ := hfwd H hH
    simp only [hpH, ↓reduceIte] at hrk
    have hleA : M.rk (H ∩ S_A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
    have hleB : M.rk (H ∩ S_B) ≤ 3 := hrB ▸ M.rk_mono Finset.inter_subset_right
    have hle4 : M.rk (H.erase p) ≤ 4 := hrH ▸ M.rk_mono (Finset.erase_subset p H)
    have hcases : (M.rk (H ∩ S_A) = 2 ∧ M.rk (H ∩ S_B) = 3) ∨
        (M.rk (H ∩ S_A) = 3 ∧ M.rk (H ∩ S_B) = 2) := by omega
    rcases hcases with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · have hBeq : H ∩ S_B = S_B := M.eq_of_subset_of_rk_eq hFB Finset.inter_subset_right (by omega)
      have hSB_sub : S_B ⊆ H := hBeq ▸ Finset.inter_subset_left
      have hne : ((H ∩ S_A).erase p).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsub : H ∩ S_A ⊆ {p} := fun x hx => by
          by_contra hne
          exact (Finset.notMem_empty x) (h ▸ Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hne, hx⟩)
        have := M.rk_mono hsub; rw [simple_rk_singleton M hS p] at this; omega
      obtain ⟨x, hx⟩ := hne
      have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
      have hxH : x ∈ H := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
      have hxA : x ∈ S_A := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
      have hxnotB : x ∉ S_B := fun h => hxp (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hxA, h⟩))
      have hclB : M.cl (S_B.erase p) = S_B :=
        M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hSB (Finset.erase_subset p S_B))
          (by rw [M.rk_cl, hrB_er, hrB])
      have hge4 : 4 ≤ M.rk (insert x (S_B.erase p)) := by
        have hne_rk : M.rk (insert x (S_B.erase p)) ≠ M.rk (S_B.erase p) := fun h =>
          hxnotB (hclB ▸ (M.mem_cl_iff).mpr h)
        have hge3 : M.rk (S_B.erase p) ≤ M.rk (insert x (S_B.erase p)) := M.rk_mono (Finset.subset_insert x _)
        omega
      have hsub : insert x (S_B.erase p) ⊆ H.erase p :=
        Finset.insert_subset (Finset.mem_erase.mpr ⟨hxp, hxH⟩) (Finset.erase_subset_erase p hSB_sub)
      have := M.rk_mono hsub
      omega
    · have hAeq : H ∩ S_A = S_A := M.eq_of_subset_of_rk_eq hFA Finset.inter_subset_right (by omega)
      have hSA_sub : S_A ⊆ H := hAeq ▸ Finset.inter_subset_left
      have hne : ((H ∩ S_B).erase p).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsub : H ∩ S_B ⊆ {p} := fun y hy => by
          by_contra hne
          exact (Finset.notMem_empty y) (h ▸ Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hne, hy⟩)
        have := M.rk_mono hsub; rw [simple_rk_singleton M hS p] at this; omega
      obtain ⟨y, hy⟩ := hne
      have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
      have hyH : y ∈ H := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1
      have hyB : y ∈ S_B := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
      have hynotA : y ∉ S_A := fun h => hyp (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨h, hyB⟩))
      have hclA : M.cl (S_A.erase p) = S_A :=
        M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hSA (Finset.erase_subset p S_A))
          (by rw [M.rk_cl, hrA_er, hrA])
      have hge4 : 4 ≤ M.rk (insert y (S_A.erase p)) := by
        have hne_rk : M.rk (insert y (S_A.erase p)) ≠ M.rk (S_A.erase p) := fun h =>
          hynotA (hclA ▸ (M.mem_cl_iff).mpr h)
        have hge3 : M.rk (S_A.erase p) ≤ M.rk (insert y (S_A.erase p)) := M.rk_mono (Finset.subset_insert y _)
        omega
      have hsub : insert y (S_A.erase p) ⊆ H.erase p :=
        Finset.insert_subset (Finset.mem_erase.mpr ⟨hyp, hyH⟩) (Finset.erase_subset_erase p hSA_sub)
      have := M.rk_mono hsub
      omega
  · rw [Finset.erase_eq_of_notMem hpH, hrH]

end TwoPlaneAndSep32

end ZmRank5RealRoots
