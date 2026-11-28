module

public import ZmRank5RealRoots.Rank3Pairs

/-!
# Rank-4 Discriminant Structural Cases (Sections 5.1, 5.3, and 5.4)

Proves the three structural branches of the sharp rank-4 discriminant theorem
(`Δ₄(M) = z₁(M)² - 4 (z₂(M) - 2)`):
1. **Section 5.1 (Disconnected matroids & exact equality characterization):**
   - `disc_double_uniform_formula`: for any simple rank-4 matroid decomposing as
     `E = L₁ ⊔ L₂` into two rank-2 flats of sizes `a, b ≥ 2`, `z₁ = a + b`, `z₂ = a b + 2`,
     and `Δ₄ = (a - b)²` (with `Δ₄ = 0 ↔ a = b`).
   - `disc_coloop_of_isSimple`: for any simple rank-4 matroid with a coloop, `Δ₄ = (w - 3)² ≥ 0`
     with `Δ₄ = 0 ↔ M.IsRank4DoubleUniform`.
   - `disc_disconnected_of_isSimple`: combines both for all disconnected simple rank-4 matroids.
2. **Section 5.3 (Case A):** Connected simple rank-4 matroid having an edge `{H₁, H₂}` in `G₂`
   with `rk(H₁ᶜ) = rk(H₂ᶜ) = 2` satisfies `Δ₄ ≥ 45 ≥ 8` (Subcase A1) or `Δ₄ ≥ 28 ≥ 8` (Subcase A2).
3. **Section 5.4 (Case B):** Connected simple rank-4 matroid with `U₄ ≥ 2` (two distinct points
   whose simplified contractions are `U_{3, 4}`) satisfies `Δ₄ ≥ 28 ≥ 8`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 0. Basic Simple Rank-4 Helpers -/

lemma z1_eq_W3_of_isSimple (M : FinMatroid α) (_hS : M.IsSimple) (hr : M.rank = 4) :
    M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ 3).card : ℤ) := by
  rw [M.zPoly_coeff_one (by omega), hr]

lemma z2_eq_f13_sub_lines_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4) :
    M.zPoly.coeff 2 =
      (∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ)) -
        (∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1)) := by
  have hg := M.gamma2_formula_of_isSimple hS hr
  have hz1 := M.z1_eq_W3_of_isSimple hS hr
  have hsumH : ∑ H ∈ M.slice M.botFlat Finset.univ 3, ((H.card : ℤ) - 2) =
      (∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ)) -
        2 * ((M.slice M.botFlat Finset.univ 3).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  linarith

lemma rk_pair_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) {x y : α} (hne : x ≠ y) :
    M.rk {x, y} = 2 := by
  have hc : ({x, y} : Finset α).card = 2 := Finset.card_pair hne
  rw [hS _ (by omega), hc]

lemma rk_compl_ge_two_of_isConnected (M : FinMatroid α) (_hS : M.IsSimple) (hr : M.rank = 4)
    (hconn : M.IsConnected) {H : Finset α} (hHrk : M.rk H = 3) :
    2 ≤ M.rk Hᶜ := by
  have hH1 : 1 ≤ H.card := by have := M.rk_le_card H; omega
  have hHc1 : 1 ≤ Hᶜ.card := by
    by_contra h0
    have hce : Hᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hHu : H = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; exact Finset.notMem_empty x (hce ▸ Finset.mem_compl.mpr hx)
    have : M.rank = 3 := by unfold rank; rw [← hHu, hHrk]
    omega
  have hsep := hconn H hH1 hHc1
  omega

lemma not_coloop_of_isConnected (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    (hconn : M.IsConnected) (e : α) : M.rk ({e}ᶜ : Finset α) = 4 := by
  have hle : M.rk ({e}ᶜ : Finset α) ≤ 4 := hr ▸ M.rk_mono (Finset.subset_univ _)
  have h1 : 1 ≤ ({e} : Finset α).card := by simp
  have h2 : 1 ≤ ({e}ᶜ : Finset α).card := by
    have hu : 4 ≤ Fintype.card α := by
      have := M.rk_le_card Finset.univ
      change M.rank ≤ (Finset.univ : Finset α).card at this
      rw [Finset.card_univ] at this; omega
    have hc := Finset.card_compl_add_card ({e} : Finset α)
    simp only [Finset.card_singleton] at hc; omega
  have hsep := hconn {e} h1 h2
  have he1 : M.rk {e} = 1 := M.rk_singleton_of_isSimple hS e
  omega

lemma rk_le_two_of_subset_flat_rk2 (M : FinMatroid α) (hS : M.IsSimple)
    {L T : Finset α} (hLrk : M.rk L = 2) (hTL : T ⊆ L) :
    M.rk T = min 2 T.card := by
  by_cases h2 : T.card ≤ 2
  · rw [hS T h2]; omega
  · have hge2 : 2 ≤ T.card := by omega
    obtain ⟨U, hUT, hU2⟩ := Finset.exists_subset_card_eq hge2
    have h1 : 2 ≤ M.rk T := by
      have := M.rk_mono hUT; rw [hS U (by omega), hU2] at this; exact this
    have h2' : M.rk T ≤ 2 := hLrk ▸ M.rk_mono hTL
    omega

/-! ### 1. Section 5.1: Disconnected Matroids and Exact Equality Characterization -/

/-- Exact `z₁`, `z₂`, and `Δ₄` formulas for a simple rank-4 matroid decomposing as
`Finset.univ = L₁ ⊔ L₂` into two disjoint rank-2 flats of sizes `a, b ≥ 2`. -/
lemma disc_double_uniform_formula (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    {L₁ L₂ : Finset α} (hL₁ : M.IsFlat L₁) (hL₂ : M.IsFlat L₂)
    (hrk1 : M.rk L₁ = 2) (hrk2 : M.rk L₂ = 2)
    (hinter : L₁ ∩ L₂ = ∅) (hunion : L₁ ∪ L₂ = Finset.univ) :
    2 ≤ L₁.card ∧ 2 ≤ L₂.card ∧
    M.zPoly.coeff 1 = (L₁.card : ℤ) + (L₂.card : ℤ) ∧
    M.zPoly.coeff 2 = (L₁.card : ℤ) * (L₂.card : ℤ) + 2 ∧
    M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = ((L₁.card : ℤ) - (L₂.card : ℤ)) ^ 2 := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have ha2 : 2 ≤ L₁.card := hrk1 ▸ M.rk_le_card L₁
  have hb2 : 2 ≤ L₂.card := hrk2 ▸ M.rk_le_card L₂
  have hdisj : Disjoint L₁ L₂ := Finset.disjoint_iff_inter_eq_empty.mpr hinter
  -- Exact rank additivity: `M.rk S = min 2 |S ∩ L₁| + min 2 |S ∩ L₂|`.
  have hrk_add : ∀ S : Finset α, M.rk S = min 2 (S ∩ L₁).card + min 2 (S ∩ L₂).card := by
    intro S
    have hS_union : (S ∩ L₁) ∪ (S ∩ L₂) = S := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
    have hS_inter : (S ∩ L₁) ∩ (S ∩ L₂) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    have hle : M.rk S ≤ M.rk (S ∩ L₁) + M.rk (S ∩ L₂) := by
      have hsub := M.rk_submod (S ∩ L₁) (S ∩ L₂)
      rw [hS_union, hS_inter, M.rk_empty] at hsub; omega
    have hge : M.rk (S ∩ L₁) + M.rk (S ∩ L₂) ≤ M.rk S := by
      have h1 := M.rk_submod L₁ S
      have h2 := M.rk_submod (L₁ ∪ S) L₂
      have hu2 : (L₁ ∪ S) ∪ L₂ = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hx : x ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      have hi2 : (L₁ ∪ S) ∩ L₂ = S ∩ L₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hxS, hx2⟩
          · exact (Finset.disjoint_left.mp hdisj hx1 hx2).elim
          · exact ⟨hxS, hx2⟩
        · rintro ⟨hxS, hx2⟩; exact ⟨Or.inr hxS, hx2⟩
      rw [Finset.inter_comm L₁ S] at h1
      rw [hu2, hi2] at h2
      change M.rank + M.rk (S ∩ L₂) ≤ M.rk (L₁ ∪ S) + M.rk L₂ at h2
      omega
    have hr1 := M.rk_le_two_of_subset_flat_rk2 hS hrk1 Finset.inter_subset_right (T := S ∩ L₁)
    have hr2 := M.rk_le_two_of_subset_flat_rk2 hS hrk2 Finset.inter_subset_right (T := S ∩ L₂)
    omega
  -- Classify `L₂_set = M.slice ∅ univ 2`.
  let P12 := (L₁ ×ˢ L₂).image (fun p => ({p.1, p.2} : Finset α))
  have hL2_eq : M.slice M.botFlat Finset.univ 2 = insert L₁ (insert L₂ P12) := by
    ext F
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset,
      Finset.subset_univ, true_and, Finset.mem_insert, Finset.mem_image, P12, Finset.mem_product]
    constructor
    · rintro ⟨hF, hrkF⟩
      rw [hrk_add F] at hrkF
      by_cases h1 : 2 ≤ (F ∩ L₁).card
      · left
        have h2 : (F ∩ L₂).card = 0 := by omega
        have hFL1 : F ⊆ L₁ := by
          intro x hx
          have hxU : x ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with h | h
          · exact h
          · exfalso
            have : x ∈ F ∩ L₂ := Finset.mem_inter.mpr ⟨hx, h⟩
            have hne := Finset.card_pos.mpr ⟨x, this⟩
            omega
        exact M.eq_of_subset_of_rk_eq hF hFL1 (by rw [hrk_add F, hrk1]; omega)
      · by_cases h2 : 2 ≤ (F ∩ L₂).card
        · right; left
          have h10 : (F ∩ L₁).card = 0 := by omega
          have hFL2 : F ⊆ L₂ := by
            intro x hx
            have hxU : x ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hxU with h | h
            · exfalso
              have : x ∈ F ∩ L₁ := Finset.mem_inter.mpr ⟨hx, h⟩
              have hne := Finset.card_pos.mpr ⟨x, this⟩
              omega
            · exact h
          exact M.eq_of_subset_of_rk_eq hF hFL2 (by rw [hrk_add F, hrk2]; omega)
        · right; right
          have hc1 : (F ∩ L₁).card = 1 := by omega
          have hc2 : (F ∩ L₂).card = 1 := by omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc2
          have hxF : x ∈ F := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
          have hyF : y ∈ F := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
          have hx1 : x ∈ L₁ := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
          have hy2 : y ∈ L₂ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
          refine ⟨(x, y), ⟨hx1, hy2⟩, ?_⟩
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact hxF
            · exact hyF
          · intro hzF
            have hzU : z ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ z
            rcases Finset.mem_union.mp hzU with h | h
            · exact Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨hzF, h⟩))
            · exact Or.inr (Finset.mem_singleton.mp (hy ▸ Finset.mem_inter.mpr ⟨hzF, h⟩))
    · rintro (rfl | rfl | ⟨⟨x, y⟩, ⟨hx1, hy2⟩, rfl⟩)
      · exact ⟨hL₁, hrk1⟩
      · exact ⟨hL₂, hrk2⟩
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx1 (h ▸ hy2)
        have hi1 : ({x, y} : Finset α) ∩ L₁ = {x} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hz1⟩
            · rfl
            · exact (Finset.disjoint_left.mp hdisj hz1 hy2).elim
          · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
        have hi2 : ({x, y} : Finset α) ∩ L₂ = {y} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hz2⟩
            · exact (Finset.disjoint_left.mp hdisj hx1 hz2).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hy2⟩
        refine ⟨fun w hw => ?_, M.rk_pair_of_isSimple hS hxy⟩
        rw [hrk_add {x, y}, hrk_add (insert w {x, y}), hi1, hi2, Finset.card_singleton, Finset.card_singleton]
        have hwU : w ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ w
        rcases Finset.mem_union.mp hwU with hw1 | hw2
        · have hwx : w ≠ x := fun h => hw (by simp [h])
          have hsub1 : ({w, x} : Finset α) ⊆ insert w {x, y} ∩ L₁ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hw1⟩
            · rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx1⟩
          have hc1 : 2 ≤ (insert w {x, y} ∩ L₁).card := by
            have := Finset.card_le_card hsub1; rwa [Finset.card_pair hwx] at this
          have hc2 : 1 ≤ (insert w {x, y} ∩ L₂).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨by simp, hy2⟩⟩
          omega
        · have hwy : w ≠ y := fun h => hw (by simp [h])
          have hsub2 : ({w, y} : Finset α) ⊆ insert w {x, y} ∩ L₂ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hw2⟩
            · rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_inter.mpr ⟨by simp, hy2⟩
          have hc2 : 2 ≤ (insert w {x, y} ∩ L₂).card := by
            have := Finset.card_le_card hsub2; rwa [Finset.card_pair hwy] at this
          have hc1 : 1 ≤ (insert w {x, y} ∩ L₁).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨by simp, hx1⟩⟩
          omega
  -- Classify `L₃_set = M.slice ∅ univ 3`.
  let H_1 := L₂.image (fun y => insert y L₁)
  let H_2 := L₁.image (fun x => insert x L₂)
  have hL3_eq : M.slice M.botFlat Finset.univ 3 = H_1 ∪ H_2 := by
    ext H
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset,
      Finset.subset_univ, true_and, Finset.mem_union, Finset.mem_image, H_1, H_2]
    constructor
    · rintro ⟨hH, hrkH⟩
      rw [hrk_add H] at hrkH
      by_cases h1 : 2 ≤ (H ∩ L₁).card
      · left
        have hc2 : (H ∩ L₂).card = 1 := by omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc2
        have hy2 : y ∈ L₂ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
        have hL1H : L₁ ⊆ H := by
          intro x hx1
          by_contra hxH
          have hlt := hH x hxH
          rw [hrk_add H, hrk_add (insert x H)] at hlt
          have hi2 : insert x H ∩ L₂ = H ∩ L₂ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzH, hz2⟩
              · exact (Finset.disjoint_left.mp hdisj hx1 hz2).elim
              · exact ⟨hzH, hz2⟩
            · rintro ⟨hzH, hz2⟩; exact ⟨Or.inr hzH, hz2⟩
          rw [hi2] at hlt; omega
        have hyH : y ∈ H := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
        refine ⟨y, hy2, ?_⟩
        ext z
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hz1)
          · exact hyH
          · exact hL1H hz1
        · intro hzH
          have hzU : z ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ z
          rcases Finset.mem_union.mp hzU with h | h
          · exact Or.inr h
          · exact Or.inl (Finset.mem_singleton.mp (hy ▸ Finset.mem_inter.mpr ⟨hzH, h⟩))
      · right
        have hc1 : (H ∩ L₁).card = 1 := by omega
        have h2 : 2 ≤ (H ∩ L₂).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
        have hx1 : x ∈ L₁ := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
        have hL2H : L₂ ⊆ H := by
          intro y hy2
          by_contra hyH
          have hlt := hH y hyH
          rw [hrk_add H, hrk_add (insert y H)] at hlt
          have hi1 : insert y H ∩ L₁ = H ∩ L₁ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzH, hz1⟩
              · exact (Finset.disjoint_left.mp hdisj hz1 hy2).elim
              · exact ⟨hzH, hz1⟩
            · rintro ⟨hzH, hz1⟩; exact ⟨Or.inr hzH, hz1⟩
          rw [hi1] at hlt; omega
        have hxH : x ∈ H := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
        refine ⟨x, hx1, ?_⟩
        ext z
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hz2)
          · exact hxH
          · exact hL2H hz2
        · intro hzH
          have hzU : z ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ z
          rcases Finset.mem_union.mp hzU with h | h
          · exact Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨hzH, h⟩))
          · exact Or.inr h
    · rintro (⟨y, hy2, rfl⟩ | ⟨x, hx1, rfl⟩)
      · have hi1 : insert y L₁ ∩ L₁ = L₁ := Finset.inter_eq_right.mpr (Finset.subset_insert _ _)
        have hi2 : insert y L₁ ∩ L₂ = {y} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hz1, hz2⟩
            · rfl
            · exact (Finset.disjoint_left.mp hdisj hz1 hz2).elim
          · rintro rfl; exact ⟨Or.inl rfl, hy2⟩
        have hrk : M.rk (insert y L₁) = 3 := by
          rw [hrk_add, hi1, hi2, Finset.card_singleton]; omega
        refine ⟨fun w hw => ?_, hrk⟩
        have hw1 : w ∉ L₁ := fun h => hw (Finset.mem_insert_of_mem h)
        have hwy : w ≠ y := fun h => hw (h ▸ Finset.mem_insert_self _ _)
        have hw2 : w ∈ L₂ := by
          rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ w) with h | h
          · exact (hw1 h).elim
          · exact h
        rw [hrk, hrk_add]
        have hc1 : 2 ≤ (insert w (insert y L₁) ∩ L₁).card := by
          have := Finset.card_le_card (Finset.subset_inter
            ((Finset.subset_insert y L₁).trans (Finset.subset_insert w (insert y L₁)))
            (Finset.Subset.refl L₁))
          omega
        have hc2 : 2 ≤ (insert w (insert y L₁) ∩ L₂).card := by
          have hsub : ({w, y} : Finset α) ⊆ insert w (insert y L₁) ∩ L₂ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hw2⟩
            · rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hy2⟩
          have := Finset.card_le_card hsub; rwa [Finset.card_pair hwy] at this
        omega
      · have hi2 : insert x L₂ ∩ L₂ = L₂ := Finset.inter_eq_right.mpr (Finset.subset_insert _ _)
        have hi1 : insert x L₂ ∩ L₁ = {x} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hz2, hz1⟩
            · rfl
            · exact (Finset.disjoint_left.mp hdisj hz1 hz2).elim
          · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
        have hrk : M.rk (insert x L₂) = 3 := by
          rw [hrk_add, hi1, hi2, Finset.card_singleton]; omega
        refine ⟨fun w hw => ?_, hrk⟩
        have hw2 : w ∉ L₂ := fun h => hw (Finset.mem_insert_of_mem h)
        have hwx : w ≠ x := fun h => hw (h ▸ Finset.mem_insert_self _ _)
        have hw1 : w ∈ L₁ := by
          rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ w) with h | h
          · exact h
          · exact (hw2 h).elim
        rw [hrk, hrk_add]
        have hc2 : 2 ≤ (insert w (insert x L₂) ∩ L₂).card := by
          have := Finset.card_le_card (Finset.subset_inter
            ((Finset.subset_insert x L₂).trans (Finset.subset_insert w (insert x L₂)))
            (Finset.Subset.refl L₂))
          omega
        have hc1 : 2 ≤ (insert w (insert x L₂) ∩ L₁).card := by
          have hsub : ({w, x} : Finset α) ⊆ insert w (insert x L₂) ∩ L₁ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hw1⟩
            · rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx1⟩
          have := Finset.card_le_card hsub; rwa [Finset.card_pair hwx] at this
        omega
  -- Compute exact sums and counts!
  have hH1_inj : Set.InjOn (fun y => insert y L₁) (L₂ : Set α) := fun y₁ hy₁ y₂ hy₂ heq => by
    dsimp only at heq
    have h1 : y₁ ∈ insert y₂ L₁ := heq ▸ Finset.mem_insert_self y₁ L₁
    rcases Finset.mem_insert.mp h1 with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hdisj h hy₁).elim
  have hH2_inj : Set.InjOn (fun x => insert x L₂) (L₁ : Set α) := fun x₁ hx₁ x₂ hx₂ heq => by
    dsimp only at heq
    have h1 : x₁ ∈ insert x₂ L₂ := heq ▸ Finset.mem_insert_self x₁ L₂
    rcases Finset.mem_insert.mp h1 with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hdisj hx₁ h).elim
  have hH12_disj : Disjoint H_1 H_2 := by
    refine Finset.disjoint_left.mpr fun H h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x, hx1, heq⟩
    have hsub : L₁ ⊆ insert x L₂ := by rw [heq]; exact Finset.subset_insert y L₁
    obtain ⟨u, hu1, hux⟩ := Finset.exists_mem_ne (by omega : 1 < L₁.card) x
    rcases Finset.mem_insert.mp (hsub hu1) with h | h
    · exact hux h
    · exact Finset.disjoint_left.mp hdisj hu1 h
  have hP12_inj : Set.InjOn (fun p : α × α => ({p.1, p.2} : Finset α)) ((L₁ ×ˢ L₂ : Finset (α × α)) : Set (α × α)) := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    dsimp only at heq
    have h1 := Finset.mem_product.mp hp₁
    have h2 := Finset.mem_product.mp hp₂
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ex : x₁ = x₂ := by
      rcases Finset.mem_insert.mp hx1 with rfl | h
      · rfl
      · exact (Finset.disjoint_left.mp hdisj h1.1 (Finset.mem_singleton.mp h ▸ h2.2)).elim
    have ey : y₁ = y₂ := by
      rcases Finset.mem_insert.mp hy1 with h | h
      · exact (Finset.disjoint_left.mp hdisj (h ▸ h2.1) h1.2).elim
      · exact Finset.mem_singleton.mp h
    exact Prod.ext ex ey
  have hL1_ne_L2 : L₁ ≠ L₂ := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < L₁.card)
    exact Finset.disjoint_left.mp hdisj hx (h ▸ hx)
  have hL1_notP : L₁ ∉ P12 := by
    intro h; rcases Finset.mem_image.mp h with ⟨⟨x, y⟩, hp, heq⟩
    exact Finset.disjoint_left.mp hdisj (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      (Finset.mem_product.mp hp).2
  have hL2_notP : L₂ ∉ P12 := by
    intro h; rcases Finset.mem_image.mp h with ⟨⟨x, y⟩, hp, heq⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1
      (heq ▸ Finset.mem_insert_self x {y})
  have hz1 : M.zPoly.coeff 1 = (L₁.card : ℤ) + (L₂.card : ℤ) := by
    rw [M.z1_eq_W3_of_isSimple hS hr, hL3_eq, Finset.card_union_of_disjoint hH12_disj,
      Finset.card_image_of_injOn hH1_inj, Finset.card_image_of_injOn hH2_inj]
    push_cast; ring
  have hsumH : ∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ) =
      2 * (L₁.card : ℤ) * (L₂.card : ℤ) + (L₁.card : ℤ) + (L₂.card : ℤ) := by
    rw [hL3_eq, Finset.sum_union hH12_disj, Finset.sum_image hH1_inj, Finset.sum_image hH2_inj]
    have hs1 : ∑ y ∈ L₂, ((insert y L₁).card : ℤ) = (L₂.card : ℤ) * ((L₁.card : ℤ) + 1) := by
      calc ∑ y ∈ L₂, ((insert y L₁).card : ℤ)
            = ∑ _y ∈ L₂, ((L₁.card : ℤ) + 1) := Finset.sum_congr rfl fun y hy => by
              rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisj h hy)]; push_cast; ring
        _ = (L₂.card : ℤ) * ((L₁.card : ℤ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ L₁, ((insert x L₂).card : ℤ) = (L₁.card : ℤ) * ((L₂.card : ℤ) + 1) := by
      calc ∑ x ∈ L₁, ((insert x L₂).card : ℤ)
            = ∑ _x ∈ L₁, ((L₂.card : ℤ) + 1) := Finset.sum_congr rfl fun x hx => by
              rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisj hx h)]; push_cast; ring
        _ = (L₁.card : ℤ) * ((L₂.card : ℤ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hs1, hs2]; ring
  have hsumL : ∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1) =
      (L₁.card : ℤ) * (L₂.card : ℤ) + (L₁.card : ℤ) + (L₂.card : ℤ) - 2 := by
    rw [hL2_eq, Finset.sum_insert (by simp [hL1_ne_L2, hL1_notP]),
      Finset.sum_insert hL2_notP, Finset.sum_image hP12_inj]
    have hsP : ∑ p ∈ L₁ ×ˢ L₂, ((({p.1, p.2} : Finset α).card : ℤ) - 1) =
        (L₁.card : ℤ) * (L₂.card : ℤ) := by
      calc ∑ p ∈ L₁ ×ˢ L₂, ((({p.1, p.2} : Finset α).card : ℤ) - 1)
            = ∑ _p ∈ L₁ ×ˢ L₂, (1 : ℤ) := Finset.sum_congr rfl fun ⟨x, y⟩ hp => by
              have hne : x ≠ y := fun h =>
                Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)
              rw [Finset.card_pair hne]; norm_num
        _ = (L₁.card : ℤ) * (L₂.card : ℤ) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul]
    rw [hsP]; ring
  have hz2 : M.zPoly.coeff 2 = (L₁.card : ℤ) * (L₂.card : ℤ) + 2 := by
    rw [M.z2_eq_f13_sub_lines_of_isSimple hS hr, hsumH, hsumL]; ring
  refine ⟨ha2, hb2, hz1, hz2, ?_⟩
  rw [hz1, hz2]; ring

/-- Forward direction: `M.IsRank4DoubleUniform` on simple rank-4 `M` forces `Δ₄(M) = 0`. -/
lemma disc_eq_zero_of_isRank4DoubleUniform_of_isSimple (M : FinMatroid α) (hS : M.IsSimple)
    (hr : M.rank = 4) (hdu : M.IsRank4DoubleUniform) :
    M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 := by
  rcases hdu with ⟨L₁, L₂, hL₁, hL₂, hrk1, hrk2, hinter, hunion, hcard⟩
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  rw [hbot] at hinter
  have hcard_eq : L₁.card = L₂.card := by
    have hc : ∀ L : Finset α, M.IsFlat L →
        (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L)).card = L.card := fun L hL => by
      have heq : M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L) = M.slice M.botFlat L 1 := by
        ext P; simp only [Finset.mem_filter, mem_flats_iff, mem_slice_iff, hbot, M.rk_empty,
          zero_add, Finset.empty_subset, true_and]
        tauto
      rw [heq, M.slice_bot_one_card_of_isSimple hS L hL]
    rw [← hc L₁ hL₁, ← hc L₂ hL₂, hcard]
  have hform := M.disc_double_uniform_formula hS hr hL₁ hL₂ hrk1 hrk2 hinter hunion
  rw [hform.2.2.2.2, hcard_eq]; ring

/-- Section 5.1 (coloop case): for a simple rank-4 matroid with a coloop `e`,
`Δ₄(M) ≥ 0` and `Δ₄(M) = 0 ↔ M.IsRank4DoubleUniform`. -/
lemma disc_coloop_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    {e : α} (hcol : M.rk ({e}ᶜ : Finset α) < 4) :
    0 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) ∧
    (M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 ↔ M.IsRank4DoubleUniform) := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  obtain ⟨hH0_flat, hH0_rk, hz1, hz2, _⟩ := M.coloop_rank4_formulas hS hr hcol
  set H₀ : Finset α := {e}ᶜ
  set w : ℕ := (M.slice M.botFlat H₀ 2).card
  have hdisc : M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = ((w : ℤ) - 3) ^ 2 := by
    rw [hz1, hz2]; ring
  -- Compare `w` against `H₀.card ≥ 3` via `M.deleteElem e` and `rank3_points_le_lines`!
  let M₃ := M.deleteElem e
  have hS3 : M₃.IsSimple := fun S hSc => by
    change M.rk (S.image Subtype.val) = S.card
    rw [hS _ (by rwa [Finset.card_image_of_injective _ Subtype.val_injective]),
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hM3_rk : M₃.rank = 3 := by
    change M.rk ((Finset.univ : Finset {x : α // x ≠ e}).image Subtype.val) = 3
    have himg : (Finset.univ : Finset {x : α // x ≠ e}).image Subtype.val = H₀ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, H₀, Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [himg, hH0_rk]
  have hbot3 : M₃.botFlat = ∅ := M₃.botFlat_eq_empty_of_isSimple hS3
  have hW1_M3 : (M₃.slice M₃.botFlat Finset.univ 1).card = H₀.card := by
    rw [M₃.slice_one_eq_image_singleton_of_isSimple hS3,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    have himg : (Finset.univ : Finset {x : α // x ≠ e}).image Subtype.val = H₀ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, H₀, Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  have hW2_M3 : (M₃.slice M₃.botFlat Finset.univ 2).card = w := by
    refine Finset.card_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_
    · intro S hSmem
      have hSm := (M₃.mem_slice_iff).mp hSmem
      rw [hbot3, M₃.rk_empty, zero_add] at hSm
      have hsub : S.image Subtype.val ⊆ H₀ := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        simp [H₀, y.2]
      refine (M.mem_slice_iff).mpr ⟨fun x hx => ?_, by rw [hbot]; exact Finset.empty_subset _, hsub, by
        rw [hbot, M.rk_empty, zero_add]; exact hSm.2.2.2⟩
      by_cases hxe : x = e
      · subst hxe
        have hsub_u : insert x (S.image Subtype.val) ∪ H₀ = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, H₀, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ, iff_true]
          exact Or.elim (em (z = x)) (fun h => Or.inl (Or.inl h)) Or.inr
        have hinter_u : insert x (S.image Subtype.val) ∩ H₀ = S.image Subtype.val := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, H₀, Finset.mem_compl, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hz, hne⟩
            · exact (hne rfl).elim
            · exact hz
          · intro hz; exact ⟨Or.inr hz, by have := hsub hz; simp [H₀] at this; exact this⟩
        have hsm := M.rk_submod (insert x (S.image Subtype.val)) H₀
        rw [hsub_u, hinter_u] at hsm
        change M.rank + M.rk (S.image Subtype.val) ≤ M.rk (insert x (S.image Subtype.val)) + M.rk H₀ at hsm
        omega
      · have hyS : (⟨x, hxe⟩ : {z : α // z ≠ e}) ∉ S := fun h => hx (Finset.mem_image.mpr ⟨_, h, rfl⟩)
        have hlt := hSm.1 ⟨x, hxe⟩ hyS
        change M.rk (S.image Subtype.val) < M.rk ((insert ⟨x, hxe⟩ S).image Subtype.val) at hlt
        rwa [Finset.image_insert] at hlt
    · intro S₁ _ S₂ _ heq
      ext y; constructor <;> intro hy
      · have : y.1 ∈ S₂.image Subtype.val := heq ▸ Finset.mem_image.mpr ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp this with ⟨z, hz, hzy⟩
        exact (Subtype.ext hzy) ▸ hz
      · have : y.1 ∈ S₁.image Subtype.val := heq.symm ▸ Finset.mem_image.mpr ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp this with ⟨z, hz, hzy⟩
        exact (Subtype.ext hzy) ▸ hz
    · intro L hL
      have hLm := (M.mem_slice_iff).mp hL
      rw [hbot, M.rk_empty, zero_add] at hLm
      let S : Finset {x : α // x ≠ e} := Finset.univ.filter (fun y => y.1 ∈ L)
      have hSimg : S.image Subtype.val = L := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hyL, rfl⟩; exact hyL
        · intro hxL
          have hne : x ≠ e := by have := hLm.2.2.1 hxL; simp [H₀] at this; exact this
          exact ⟨⟨x, hne⟩, hxL, rfl⟩
      refine ⟨S, (M₃.mem_slice_iff).mpr ⟨fun y hy => ?_, by rw [hbot3]; exact Finset.empty_subset _,
        Finset.subset_univ _, by rw [hbot3, M₃.rk_empty, zero_add]; change M.rk (S.image Subtype.val) = 2; rw [hSimg, hLm.2.2.2]⟩, hSimg⟩
      have hyL : y.1 ∉ L := fun h => hy (by simp [S, h])
      change M.rk (S.image Subtype.val) < M.rk ((insert y S).image Subtype.val)
      rw [Finset.image_insert, hSimg]
      exact hLm.1 y.1 hyL
  have hH0_le_w : H₀.card ≤ w := by
    rw [← hW1_M3, ← hW2_M3]
    exact M₃.rank3_points_le_lines M₃.isFlat_botFlat (by rw [hM3_rk, M₃.rk_botFlat])
  have hH0_ge3 : 3 ≤ H₀.card := hH0_rk ▸ M.rk_le_card H₀
  refine ⟨by rw [hdisc]; positivity, ⟨fun h0 => ?_, M.disc_eq_zero_of_isRank4DoubleUniform_of_isSimple hS hr⟩⟩
  rw [hdisc] at h0
  have hw3 : w = 3 := by nlinarith
  have hH0_card3 : H₀.card = 3 := by omega
  have huniv_card4 : Fintype.card α = 4 := by
    have := Finset.card_compl_add_card ({e} : Finset α)
    simp only [Finset.card_singleton] at this
    change H₀.card + 1 = Fintype.card α at this
    omega
  -- Since `|univ| = 4 = M.rank`, `M` is Boolean `U_{4, 4} = U_{2, 2} ⊕ U_{2, 2}`!
  have hbool : ∀ S : Finset α, M.rk S = S.card := fun S => by
    have h1 := M.rk_le_card S
    have h2 := M.rk_le_card Sᶜ
    have h3 := M.rk_submod S Sᶜ
    rw [Finset.union_compl, Finset.inter_compl, M.rk_empty] at h3
    have hc := Finset.card_compl_add_card S
    change M.rank + 0 ≤ M.rk S + M.rk Sᶜ at h3
    omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < H₀.card)
  have hL1c : ({e, x₁} : Finset α).card = 2 := by
    have hne : e ≠ x₁ := by simp [H₀] at hx₁; exact Ne.symm hx₁
    exact Finset.card_pair hne
  let L₁ : Finset α := {e, x₁}
  let L₂ : Finset α := L₁ᶜ
  have hL2c : L₂.card = 2 := by
    have := Finset.card_compl_add_card L₁
    change L₂.card + ({e, x₁} : Finset α).card = Fintype.card α at this
    omega
  have hflat_all : ∀ S : Finset α, M.IsFlat S := fun S x hx => by
    rw [hbool S, hbool (insert x S), Finset.card_insert_of_notMem hx]; omega
  refine ⟨L₁, L₂, hflat_all L₁, hflat_all L₂, by rw [hbool L₁, hL1c], by rw [hbool L₂, hL2c],
    by rw [hbot]; exact Finset.inter_compl L₁, Finset.union_compl L₁, ?_⟩
  have hcnt : ∀ L : Finset α, (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L)).card = L.card := fun L => by
    have heq : M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L) = M.slice M.botFlat L 1 := by
      ext P; simp only [Finset.mem_filter, mem_flats_iff, mem_slice_iff, hbot, M.rk_empty,
        zero_add, Finset.empty_subset, true_and]; tauto
    rw [heq, M.slice_bot_one_card_of_isSimple hS L (hflat_all L)]
  rw [hcnt L₁, hcnt L₂, hL1c, hL2c]

/-- Complete Section 5.1: every disconnected simple rank-4 matroid satisfies `Δ₄ ≥ 0` and
`Δ₄ = 0 ↔ M.IsRank4DoubleUniform`. -/
lemma disc_disconnected_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    (hdisc : ¬ M.IsConnected) :
    0 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) ∧
    (M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 ↔ M.IsRank4DoubleUniform) := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  unfold IsConnected at hdisc
  push Not at hdisc
  obtain ⟨A, hA1, hAc1, hsep⟩ := hdisc
  have hsub := M.rk_submod A Aᶜ
  rw [Finset.union_compl, Finset.inter_compl, M.rk_empty] at hsub
  change M.rank + 0 ≤ M.rk A + M.rk Aᶜ at hsub
  have hrkA_ge1 : 1 ≤ M.rk A := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have := M.rk_mono (Finset.singleton_subset_iff.mpr hx)
    rw [M.rk_singleton_of_isSimple hS x] at this; exact this
  have hrkAc_ge1 : 1 ≤ M.rk Aᶜ := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Aᶜ.card)
    have := M.rk_mono (Finset.singleton_subset_iff.mpr hx)
    rw [M.rk_singleton_of_isSimple hS x] at this; exact this
  have hsum4 : M.rk A + M.rk Aᶜ = 4 := by omega
  by_cases hA_rk1 : M.rk A = 1
  · have hA_c1 : A.card = 1 := by
      by_contra hne
      obtain ⟨U, hUA, hU2⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.card by omega)
      have := M.rk_mono hUA; rw [hS U (by omega), hU2] at this; omega
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hA_c1
    exact M.disc_coloop_of_isSimple hS hr (e := e) (by omega)
  · by_cases hAc_rk1 : M.rk Aᶜ = 1
    · have hAc_c1 : Aᶜ.card = 1 := by
        by_contra hne
        obtain ⟨U, hUA, hU2⟩ := Finset.exists_subset_card_eq (show 2 ≤ Aᶜ.card by omega)
        have := M.rk_mono hUA; rw [hS U (by omega), hU2] at this; omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hAc_c1
      have hA_eq : A = {e}ᶜ := by rw [← compl_compl A, he]
      rw [hA_eq, compl_compl, M.rk_singleton_of_isSimple hS e] at hsum4
      exact M.disc_coloop_of_isSimple hS hr (e := e) (by omega)
    · have hrkA2 : M.rk A = 2 := by omega
      have hrkAc2 : M.rk Aᶜ = 2 := by omega
      have hA_flat : M.IsFlat A := fun x hx => by
        by_contra hle
        have h1 := M.rk_submod (insert x A) Aᶜ
        have hu : insert x A ∪ Aᶜ = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_univ, iff_true]
          exact Or.elim (em (z ∈ A)) (fun h => Or.inl (Or.inr h)) Or.inr
        have hxAc : x ∈ Aᶜ := Finset.mem_compl.mpr hx
        have hsub1 : ({x} : Finset α) ⊆ insert x A ∩ Aᶜ :=
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxAc⟩)
        have hi1 : 1 ≤ M.rk (insert x A ∩ Aᶜ) := by
          have := M.rk_mono hsub1; rwa [M.rk_singleton_of_isSimple hS x] at this
        rw [hu] at h1; change M.rank + M.rk (insert x A ∩ Aᶜ) ≤ _ at h1; omega
      have hAc_flat : M.IsFlat Aᶜ := fun x hx => by
        by_contra hle
        have h1 := M.rk_submod (insert x Aᶜ) A
        have hu : insert x Aᶜ ∪ A = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_univ, iff_true]
          exact Or.elim (em (z ∈ A)) Or.inr (fun h => Or.inl (Or.inr h))
        have hxA : x ∈ A := by simpa using hx
        have hsub1 : ({x} : Finset α) ⊆ insert x Aᶜ ∩ A :=
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxA⟩)
        have hi1 : 1 ≤ M.rk (insert x Aᶜ ∩ A) := by
          have := M.rk_mono hsub1; rwa [M.rk_singleton_of_isSimple hS x] at this
        rw [hu] at h1; change M.rank + M.rk (insert x Aᶜ ∩ A) ≤ _ at h1; omega
      have hform := M.disc_double_uniform_formula hS hr hA_flat hAc_flat hrkA2 hrkAc2
        (Finset.inter_compl A) (Finset.union_compl A)
      refine ⟨by rw [hform.2.2.2.2]; positivity,
        ⟨fun h0 => ?_, M.disc_eq_zero_of_isRank4DoubleUniform_of_isSimple hS hr⟩⟩
      rw [hform.2.2.2.2] at h0
      have hceq : A.card = Aᶜ.card := by nlinarith
      refine ⟨A, Aᶜ, hA_flat, hAc_flat, hrkA2, hrkAc2, by rw [hbot]; exact Finset.inter_compl A,
        Finset.union_compl A, ?_⟩
      have hcnt : ∀ L : Finset α, M.IsFlat L →
          (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L)).card = L.card := fun L hL => by
        have heq : M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L) = M.slice M.botFlat L 1 := by
          ext P; simp only [Finset.mem_filter, mem_flats_iff, mem_slice_iff, hbot, M.rk_empty,
            zero_add, Finset.empty_subset, true_and]; tauto
        rw [heq, M.slice_bot_one_card_of_isSimple hS L hL]
      rw [hcnt A hA_flat, hcnt Aᶜ hAc_flat, hceq]

/-! ### 2. Section 5.3: Case A (Adjacent Degree-`≥ 2` Vertices in `G₂`) -/

private lemma disc_caseA1_alg (a b c' : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c') :
    8 ≤ (3 + (a : ℤ) * (b : ℤ) * (c' : ℤ)) ^ 2 -
      4 * (3 + ((a : ℤ) + (b : ℤ) + (c' : ℤ)) -
        ((a : ℤ) * (b : ℤ) + (b : ℤ) * (c' : ℤ) + (c' : ℤ) * (a : ℤ)) +
        3 * (a : ℤ) * (b : ℤ) * (c' : ℤ) - 2) := by
  set x : ℤ := (a : ℤ) - 1
  set y : ℤ := (b : ℤ) - 1
  set z : ℤ := (c' : ℤ) - 1
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hz1 : 1 ≤ z := by omega
  have ha_eq : (a : ℤ) = x + 1 := by omega
  have hb_eq : (b : ℤ) = y + 1 := by omega
  have hc'_eq : (c' : ℤ) = z + 1 := by omega
  rw [ha_eq, hb_eq, hc'_eq]
  have hid : (3 + (x + 1) * (y + 1) * (z + 1)) ^ 2 -
      4 * (3 + (x + 1 + (y + 1) + (z + 1)) -
        ((x + 1) * (y + 1) + (y + 1) * (z + 1) + (z + 1) * (x + 1)) +
        3 * (x + 1) * (y + 1) * (z + 1) - 2) =
      (x + y + z + x * y + y * z + z * x + x * y * z) ^ 2 - 4 * (x * y * z) := by ring
  rw [hid]
  have h1 : 0 ≤ (x + y + z + x * y + y * z + z * x - 6) := by nlinarith only [hx1, hy1, hz1]
  have h2 : 1 ≤ x * y * z := by
    have hxy : 1 ≤ x * y := by nlinarith only [hx1, hy1]
    nlinarith only [hxy, hz1]
  nlinarith only [h1, h2]

private lemma disc_caseA2_alg (a b c₀ : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c₀) :
    8 ≤ (2 + (a : ℤ) + (b : ℤ) + (a : ℤ) * (b : ℤ) * (c₀ : ℤ)) ^ 2 -
      4 * (3 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + (c₀ : ℤ) -
        ((a : ℤ) + (b : ℤ)) * (c₀ : ℤ) + 3 * (a : ℤ) * (b : ℤ) * (c₀ : ℤ) - 2) := by
  have hid : (2 + (a : ℤ) + (b : ℤ) + (a : ℤ) * (b : ℤ) * (c₀ : ℤ)) ^ 2 -
      4 * (3 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + (c₀ : ℤ) -
        ((a : ℤ) + (b : ℤ)) * (c₀ : ℤ) + 3 * (a : ℤ) * (b : ℤ) * (c₀ : ℤ) - 2) =
      ((a : ℤ) * (b : ℤ) * (c₀ : ℤ)) ^ 2 + 2 * ((a : ℤ) * (b : ℤ) * (c₀ : ℤ)) * ((a : ℤ) + (b : ℤ) - 4) +
        ((a : ℤ) - (b : ℤ)) ^ 2 + 4 * ((a : ℤ) + (b : ℤ) - 1) * (c₀ : ℤ) := by ring
  rw [hid]
  have ha_z : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hb_z : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hc0_z : (1 : ℤ) ≤ (c₀ : ℤ) := by exact_mod_cast hc
  have hab : (4 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by nlinarith only [ha_z, hb_z]
  have habc : (4 : ℤ) ≤ (a : ℤ) * (b : ℤ) * (c₀ : ℤ) := by nlinarith only [hab, hc0_z]
  have hsq : 0 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  nlinarith only [ha_z, hb_z, hc0_z, habc, hsq]

/-- Unified Subcase A1 (`rk(A ∪ B) = 3`): handles both `H₃ ∩ C = ∅` and `H₃ ∩ C = {p}`
simultaneously and proves `Δ₄(M) ≥ 45 ≥ 8`. -/
private lemma disc_caseA1_ge_eight (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    (hconn : M.IsConnected)
    {H₁ H₂ : Finset α} (hH₁ : M.IsFlat H₁) (hH₂ : M.IsFlat H₂)
    (hH₁_rk : M.rk H₁ = 3) (hH₂_rk : M.rk H₂ = 3)
    (hU12 : H₁ ∪ H₂ = Finset.univ) (hCrk : M.rk (H₁ ∩ H₂) = 2)
    (hArk : M.rk H₁ᶜ = 2) (hBrk : M.rk H₂ᶜ = 2)
    (hABrk : M.rk (H₁ᶜ ∪ H₂ᶜ) = 3) :
    8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  set C := H₁ ∩ H₂
  set A := H₁ᶜ
  set B := H₂ᶜ
  set H₃ := M.cl (A ∪ B)
  have hH₃ : M.IsFlat H₃ := M.isFlat_cl _
  have hH₃_rk : M.rk H₃ = 3 := by rw [M.rk_cl, hABrk]
  have hC_flat : M.IsFlat C := M.isFlat_inter hH₁ hH₂
  -- Disjointness & partition of `univ = A ⊔ B ⊔ C`.
  have hA_sub_H2 : A ⊆ H₂ := fun x hx => by
    rcases Finset.mem_union.mp (hU12 ▸ Finset.mem_univ x) with h | h
    · exact ((Finset.mem_compl.mp hx) h).elim
    · exact h
  have hB_sub_H1 : B ⊆ H₁ := fun x hx => by
    rcases Finset.mem_union.mp (hU12 ▸ Finset.mem_univ x) with h | h
    · exact h
    · exact ((Finset.mem_compl.mp hx) h).elim
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
    (Finset.mem_compl.mp hxA) (hB_sub_H1 hxB)
  have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC =>
    (Finset.mem_compl.mp hxA) (Finset.mem_inter.mp hxC).1
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (Finset.mem_compl.mp hxB) (Finset.mem_inter.mp hxC).2
  have hP_card_le1 : (H₃ ∩ C).card ≤ 1 := by
    have hnot : ¬ (C ⊆ H₃) := fun hsub => by
      have hu : Finset.univ ⊆ H₃ := fun x _ => by
        by_cases hx1 : x ∈ H₁
        · by_cases hx2 : x ∈ H₂
          · exact hsub (Finset.mem_inter.mpr ⟨hx1, hx2⟩)
          · exact M.subset_cl _ (Finset.mem_union_right _ (Finset.mem_compl.mpr hx2))
        · exact M.subset_cl _ (Finset.mem_union_left _ (Finset.mem_compl.mpr hx1))
      have := M.rk_mono hu; change M.rank ≤ M.rk H₃ at this; omega
    have hlt : M.rk (H₃ ∩ C) < 2 := by
      have hne : H₃ ∩ C ≠ C := fun h => hnot (by rw [← h]; exact Finset.inter_subset_left)
      exact hCrk ▸ M.rk_lt_of_ssubset (M.isFlat_inter hH₃ hC_flat)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩)
    by_contra hgt
    obtain ⟨U, hUsub, hU2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (H₃ ∩ C).card by omega)
    have := M.rk_mono hUsub; rw [hS U (by omega), hU2] at this; omega
  set P := H₃ ∩ C
  set C' := C \ P
  set L₁ := H₂ ∩ H₃
  set L₂ := H₁ ∩ H₃
  have hC'_eq : C' = H₃ᶜ := by
    ext x; simp only [C', P, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
    constructor
    · rintro ⟨hxC, hnot⟩ hx3; exact hnot ⟨hx3, hxC⟩
    · intro hx3
      have hxA : x ∉ A := fun h => hx3 (M.subset_cl _ (Finset.mem_union_left _ h))
      have hxB : x ∉ B := fun h => hx3 (M.subset_cl _ (Finset.mem_union_right _ h))
      have hx1 : x ∈ H₁ := by simpa [A] using hxA
      have hx2 : x ∈ H₂ := by simpa [B] using hxB
      exact ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, fun h => hx3 h.1⟩
  have hC'_rk : 2 ≤ M.rk C' := by rw [hC'_eq]; exact M.rk_compl_ge_two_of_isConnected hS hr hconn hH₃_rk
  have hH3_eq : H₃ = A ∪ B ∪ P := by
    ext x; simp only [Finset.mem_union, P, Finset.mem_inter]
    constructor
    · intro hx3
      by_cases hx1 : x ∈ H₁
      · by_cases hx2 : x ∈ H₂
        · exact Or.inr ⟨hx3, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
        · exact Or.inl (Or.inr (Finset.mem_compl.mpr hx2))
      · exact Or.inl (Or.inl (Finset.mem_compl.mpr hx1))
    · rintro ((hxA | hxB) | ⟨hx3, _⟩)
      · exact M.subset_cl _ (Finset.mem_union_left _ hxA)
      · exact M.subset_cl _ (Finset.mem_union_right _ hxB)
      · exact hx3
  have hH2_eq : H₂ = A ∪ C' ∪ P := by
    ext x; simp only [Finset.mem_union, C', P, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro hx2
      by_cases hx1 : x ∈ H₁
      · by_cases hx3 : x ∈ H₃
        · exact Or.inr ⟨hx3, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
        · exact Or.inl (Or.inr ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, fun h => hx3 h.1⟩)
      · exact Or.inl (Or.inl (Finset.mem_compl.mpr hx1))
    · rintro ((hxA | ⟨hxC, _⟩) | ⟨_, hxC⟩)
      · exact hA_sub_H2 hxA
      · exact (Finset.mem_inter.mp hxC).2
      · exact (Finset.mem_inter.mp hxC).2
  have hH1_eq : H₁ = B ∪ C' ∪ P := by
    ext x; simp only [Finset.mem_union, C', P, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro hx1
      by_cases hx2 : x ∈ H₂
      · by_cases hx3 : x ∈ H₃
        · exact Or.inr ⟨hx3, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
        · exact Or.inl (Or.inr ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, fun h => hx3 h.1⟩)
      · exact Or.inl (Or.inl (Finset.mem_compl.mpr hx2))
    · rintro ((hxB | ⟨hxC, _⟩) | ⟨_, hxC⟩)
      · exact hB_sub_H1 hxB
      · exact (Finset.mem_inter.mp hxC).1
      · exact (Finset.mem_inter.mp hxC).1
  have hL1_eq : L₁ = A ∪ P := by
    ext x; simp only [L₁, Finset.mem_inter, Finset.mem_union, P]
    constructor
    · rintro ⟨hx2, hx3⟩
      by_cases hx1 : x ∈ H₁
      · exact Or.inr ⟨hx3, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
      · exact Or.inl (Finset.mem_compl.mpr hx1)
    · rintro (hxA | ⟨hx3, hxC⟩)
      · exact ⟨hA_sub_H2 hxA, M.subset_cl _ (Finset.mem_union_left _ hxA)⟩
      · exact ⟨(Finset.mem_inter.mp hxC).2, hx3⟩
  have hL2_eq : L₂ = B ∪ P := by
    ext x; simp only [L₂, Finset.mem_inter, Finset.mem_union, P]
    constructor
    · rintro ⟨hx1, hx3⟩
      by_cases hx2 : x ∈ H₂
      · exact Or.inr ⟨hx3, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
      · exact Or.inl (Finset.mem_compl.mpr hx2)
    · rintro (hxB | ⟨hx3, hxC⟩)
      · exact ⟨hB_sub_H1 hxB, M.subset_cl _ (Finset.mem_union_right _ hxB)⟩
      · exact ⟨(Finset.mem_inter.mp hxC).1, hx3⟩
  have hC_eq : C = C' ∪ P := by
    ext x; simp only [C', P, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hL1_flat : M.IsFlat L₁ := M.isFlat_inter hH₂ hH₃
  have hL2_flat : M.IsFlat L₂ := M.isFlat_inter hH₁ hH₃
  have hL1_rk : M.rk L₁ = 2 := by
    have hge : 2 ≤ M.rk L₁ := hArk ▸ M.rk_mono (by rw [hL1_eq]; exact Finset.subset_union_left)
    have hne : L₁ ≠ H₂ := fun h => by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (hC'_rk.trans (M.rk_le_card C')))
      have hzH2 : z ∈ H₂ := by rw [hH2_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
      have hzH3 : z ∈ H₃ := (Finset.mem_inter.mp (h ▸ hzH2)).2
      exact (Finset.mem_compl.mp (hC'_eq ▸ hz)) hzH3
    have hlt := M.rk_lt_of_ssubset hL1_flat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
    omega
  have hL2_rk : M.rk L₂ = 2 := by
    have hge : 2 ≤ M.rk L₂ := hBrk ▸ M.rk_mono (by rw [hL2_eq]; exact Finset.subset_union_left)
    have hne : L₂ ≠ H₁ := fun h => by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (hC'_rk.trans (M.rk_le_card C')))
      have hzH1 : z ∈ H₁ := by rw [hH1_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
      have hzH3 : z ∈ H₃ := (Finset.mem_inter.mp (h ▸ hzH1)).2
      exact (Finset.mem_compl.mp (hC'_eq ▸ hz)) hzH3
    have hlt := M.rk_lt_of_ssubset hL2_flat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
    omega
  -- Pairwise disjointness among `A, B, C', P`.
  have hAC'_disj : Disjoint A C' := Disjoint.mono_right Finset.sdiff_subset hAC_disj
  have hBC'_disj : Disjoint B C' := Disjoint.mono_right Finset.sdiff_subset hBC_disj
  have hAP_disj : Disjoint A P := Disjoint.mono_right Finset.inter_subset_right hAC_disj
  have hBP_disj : Disjoint B P := Disjoint.mono_right Finset.inter_subset_right hBC_disj
  have hC'P_disj : Disjoint C' P := Finset.sdiff_disjoint
  have h_univ : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C' ∨ x ∈ P := fun x => by
    by_cases hx1 : x ∈ H₁
    · by_cases hx2 : x ∈ H₂
      · by_cases hx3 : x ∈ H₃
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hx3, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩)))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, fun h => hx3 (Finset.mem_inter.mp h).1⟩)))
      · exact Or.inr (Or.inl (Finset.mem_compl.mpr hx2))
    · exact Or.inl (Finset.mem_compl.mpr hx1)
  -- Helper: any 2 points from distinct blocks of `{A, B, C'}` form a 2-point flat!
  have hpair_flat : ∀ (X Y Z : Finset α) (HX HY HZ LX LY : Finset α),
      M.IsFlat HX → M.IsFlat HY → M.IsFlat HZ →
      M.IsFlat LX → M.IsFlat LY → M.rk LX = 2 → M.rk LY = 2 →
      HZ = X ∪ Y ∪ P → LX = X ∪ P → LY = Y ∪ P →
      LX ⊆ HY → LY ⊆ HX → Disjoint X HX → Disjoint Y HY → Disjoint X Y →
      ∀ x ∈ X, ∀ y ∈ Y, M.IsFlat ({x, y} : Finset α) ∧ M.rk ({x, y} : Finset α) = 2 := by
    intro X Y Z HX HY HZ LX LY hHX hHY hHZ hLX hLY hrLX hrLY hHZeq hLXeq hLYeq hLXHY hLYHX hdXHX hdYHY hdXY x hxX y hyY
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdXY hxX (h ▸ hyY)
    have hrk2 : M.rk ({x, y} : Finset α) = 2 := M.rk_pair_of_isSimple hS hxy
    refine ⟨fun w hw => ?_, hrk2⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {x, y} := by
      rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {x, y}); omega
    have hcl_sub : M.cl {x, y} ⊆ HZ :=
      M.cl_subset_of_isFlat hHZ (by
        intro z hz; rw [hHZeq]; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxX)
        · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hyY))
    have hwHZ : w ∈ HZ := hcl_sub hw_cl
    rw [hHZeq] at hwHZ
    rcases Finset.mem_union.mp hwHZ with hwXY | hwP
    · rcases Finset.mem_union.mp hwXY with hwX | hwY
      · have hwx : w ≠ x := fun h => hw (by simp [h])
        have hLX_eq : LX = M.cl {x, w} := (M.unique_line_of_ne hS hwx.symm).2.2 LX hLX hrLX
          (hLXeq ▸ Finset.mem_union_left _ hxX) (hLXeq ▸ Finset.mem_union_left _ hwX)
        have hsub : LX ⊆ M.cl {x, y} := by
          rw [hLX_eq]
          exact M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
        have heq : LX = M.cl {x, y} := M.eq_of_subset_of_rk_eq hLX hsub (by rw [hrLX, M.rk_cl, hrk2])
        exact Finset.disjoint_left.mp hdYHY hyY (hLXHY (heq ▸ M.subset_cl _ (by simp)))
      · have hwy : w ≠ y := fun h => hw (by simp [h])
        have hLY_eq : LY = M.cl {y, w} := (M.unique_line_of_ne hS hwy.symm).2.2 LY hLY hrLY
          (hLYeq ▸ Finset.mem_union_left _ hyY) (hLYeq ▸ Finset.mem_union_left _ hwY)
        have hsub : LY ⊆ M.cl {x, y} := by
          rw [hLY_eq]
          exact M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
        have heq : LY = M.cl {x, y} := M.eq_of_subset_of_rk_eq hLY hsub (by rw [hrLY, M.rk_cl, hrk2])
        exact Finset.disjoint_left.mp hdXHX hxX (hLYHX (heq ▸ M.subset_cl _ (by simp)))
    · have hwx : w ≠ x := fun h => hw (by simp [h])
      have hLX_eq : LX = M.cl {x, w} := (M.unique_line_of_ne hS hwx.symm).2.2 LX hLX hrLX
        (hLXeq ▸ Finset.mem_union_left _ hxX) (hLXeq ▸ Finset.mem_union_right _ hwP)
      have hsub : LX ⊆ M.cl {x, y} := by
        rw [hLX_eq]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq : LX = M.cl {x, y} := M.eq_of_subset_of_rk_eq hLX hsub (by rw [hrLX, M.rk_cl, hrk2])
      exact Finset.disjoint_left.mp hdYHY hyY (hLXHY (heq ▸ M.subset_cl _ (by simp)))
  have hAB_flat : ∀ x ∈ A, ∀ y ∈ B, M.IsFlat ({x, y} : Finset α) ∧ M.rk ({x, y} : Finset α) = 2 :=
    hpair_flat A B C' H₁ H₂ H₃ L₁ L₂ hH₁ hH₂ hH₃ hL1_flat hL2_flat hL1_rk hL2_rk hH3_eq hL1_eq hL2_eq
      Finset.inter_subset_left Finset.inter_subset_left disjoint_compl_left disjoint_compl_left hAB_disj
  have hAC'_flat : ∀ x ∈ A, ∀ z ∈ C', M.IsFlat ({x, z} : Finset α) ∧ M.rk ({x, z} : Finset α) = 2 :=
    hpair_flat A C' B H₁ H₃ H₂ L₁ C hH₁ hH₃ hH₂ hL1_flat hC_flat hL1_rk hCrk hH2_eq hL1_eq hC_eq
      Finset.inter_subset_right Finset.inter_subset_left disjoint_compl_left (hC'_eq ▸ disjoint_compl_left) hAC'_disj
  have hBC'_flat : ∀ y ∈ B, ∀ z ∈ C', M.IsFlat ({y, z} : Finset α) ∧ M.rk ({y, z} : Finset α) = 2 :=
    hpair_flat B C' A H₂ H₃ H₁ L₂ C hH₂ hH₃ hH₁ hL2_flat hC_flat hL2_rk hCrk hH1_eq hL2_eq hC_eq
      Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_left (hC'_eq ▸ disjoint_compl_left) hBC'_disj
  -- Exact classification of `L₂_set`.
  let E_AB := (A ×ˢ B).image (fun p => ({p.1, p.2} : Finset α))
  let E_BC := (B ×ˢ C').image (fun p => ({p.1, p.2} : Finset α))
  let E_CA := (A ×ˢ C').image (fun p => ({p.1, p.2} : Finset α))
  have hL2_eq_set : M.slice M.botFlat Finset.univ 2 =
      insert L₁ (insert L₂ (insert C (E_AB ∪ E_BC ∪ E_CA))) := by
    ext L
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
      true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_BC, E_CA]
    constructor
    · rintro ⟨hL, hrkL⟩
      by_cases h1 : 2 ≤ (L ∩ L₁).card
      · left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ L₁).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 L₁ hL1_flat hL1_rk hu1.2 hv1.2).symm
      by_cases h2 : 2 ≤ (L ∩ L₂).card
      · right; left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ L₂).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 L₂ hL2_flat hL2_rk hu1.2 hv1.2).symm
      by_cases h3 : 2 ≤ (L ∩ C).card
      · right; right; left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ C).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 C hC_flat hCrk hu1.2 hv1.2).symm
      right; right; right
      have hLcard2 : 2 ≤ L.card := hrkL ▸ M.rk_le_card L
      have hLP : Disjoint L P := by
        refine Finset.disjoint_left.mpr fun p hpL hpP => ?_
        obtain ⟨u, huL, hup⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) p
        rcases h_univ u with huA | huB | huC' | huP
        · have hsub : ({p, u} : Finset α) ⊆ L ∩ L₁ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨hpL, hL1_eq ▸ Finset.mem_union_right _ hpP⟩
            · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huL, hL1_eq ▸ Finset.mem_union_left _ huA⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hup.symm] at this; omega
        · have hsub : ({p, u} : Finset α) ⊆ L ∩ L₂ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨hpL, hL2_eq ▸ Finset.mem_union_right _ hpP⟩
            · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huL, hL2_eq ▸ Finset.mem_union_left _ huB⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hup.symm] at this; omega
        · have hsub : ({p, u} : Finset α) ⊆ L ∩ C := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨hpL, hC_eq ▸ Finset.mem_union_right _ hpP⟩
            · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huL, hC_eq ▸ Finset.mem_union_left _ huC'⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hup.symm] at this; omega
        · have hsub : ({p, u} : Finset α) ⊆ P := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hpP
            · rw [Finset.mem_singleton.mp hz]; exact huP
          have := Finset.card_le_card hsub; rw [Finset.card_pair hup.symm] at this; omega
      obtain ⟨u, huL, v, hvL, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hnot_same : ∀ (X LX : Finset α), X ⊆ LX → (L ∩ LX).card < 2 → ¬ (u ∈ X ∧ v ∈ X) := by
        intro X LX hXL hlt ⟨huX, hvX⟩
        have hsub : ({u, v} : Finset α) ⊆ L ∩ LX := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨huL, hXL huX⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hvL, hXL hvX⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; omega
      have hA_L1 : A ⊆ L₁ := by rw [hL1_eq]; exact Finset.subset_union_left
      have hB_L2 : B ⊆ L₂ := by rw [hL2_eq]; exact Finset.subset_union_left
      have hC'_C : C' ⊆ C := by rw [hC_eq]; exact Finset.subset_union_left
      rcases h_univ u with huA | huB | huC' | huP
      · rcases h_univ v with hvA | hvB | hvC' | hvP
        · exact (hnot_same A L₁ hA_L1 (by omega) ⟨huA, hvA⟩).elim
        · left; left; refine ⟨(u, v), ⟨huA, hvB⟩, ?_⟩
          dsimp only; have hf := hAB_flat u huA v hvB
          exact M.eq_of_subset_of_rk_eq hf.1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [hf.2, hrkL])
        · right; refine ⟨(u, v), ⟨huA, hvC'⟩, ?_⟩
          dsimp only; have hf := hAC'_flat u huA v hvC'
          exact M.eq_of_subset_of_rk_eq hf.1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [hf.2, hrkL])
        · exact (Finset.disjoint_left.mp hLP hvL hvP).elim
      · rcases h_univ v with hvA | hvB | hvC' | hvP
        · left; left; refine ⟨(v, u), ⟨hvA, huB⟩, ?_⟩
          dsimp only; have hf := hAB_flat v hvA u huB
          exact M.eq_of_subset_of_rk_eq hf.1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [hf.2, hrkL])
        · exact (hnot_same B L₂ hB_L2 (by omega) ⟨huB, hvB⟩).elim
        · left; right; refine ⟨(u, v), ⟨huB, hvC'⟩, ?_⟩
          dsimp only; have hf := hBC'_flat u huB v hvC'
          exact M.eq_of_subset_of_rk_eq hf.1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [hf.2, hrkL])
        · exact (Finset.disjoint_left.mp hLP hvL hvP).elim
      · rcases h_univ v with hvA | hvB | hvC' | hvP
        · right; refine ⟨(v, u), ⟨hvA, huC'⟩, ?_⟩
          dsimp only; have hf := hAC'_flat v hvA u huC'
          exact M.eq_of_subset_of_rk_eq hf.1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [hf.2, hrkL])
        · left; right; refine ⟨(v, u), ⟨hvB, huC'⟩, ?_⟩
          dsimp only; have hf := hBC'_flat v hvB u huC'
          exact M.eq_of_subset_of_rk_eq hf.1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [hf.2, hrkL])
        · exact (hnot_same C' C hC'_C (by omega) ⟨huC', hvC'⟩).elim
        · exact (Finset.disjoint_left.mp hLP hvL hvP).elim
      · exact (Finset.disjoint_left.mp hLP huL huP).elim
    · rintro (rfl | rfl | rfl | ((⟨⟨x, y⟩, ⟨hxA, hyB⟩, rfl⟩ | ⟨⟨y, z⟩, ⟨hyB, hzC⟩, rfl⟩) | ⟨⟨x, z⟩, ⟨hxA, hzC⟩, rfl⟩))
      · exact ⟨hL1_flat, hL1_rk⟩
      · exact ⟨hL2_flat, hL2_rk⟩
      · exact ⟨hC_flat, hCrk⟩
      · exact hAB_flat x hxA y hyB
      · exact hBC'_flat y hyB z hzC
      · exact hAC'_flat x hxA z hzC
  -- Exact classification of `L₃_set`: `{H₁, H₂, H₃}` plus `A × B × C'`.
  let T_ABC := ((A ×ˢ B) ×ˢ C').image (fun t => ({t.1.1, t.1.2, t.2} : Finset α))
  have htriple_flat : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C',
      M.IsFlat ({x, y, z} : Finset α) ∧ M.rk ({x, y, z} : Finset α) = 3 := by
    intro x hxA y hyB z hzC'
    have hxy := hAB_flat x hxA y hyB
    have hz_not : z ∉ ({x, y} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
      · exact Finset.disjoint_left.mp hAC'_disj hxA hzC'
      · exact Finset.disjoint_left.mp hBC'_disj hyB hzC'
    have hrk3 : M.rk ({x, y, z} : Finset α) = 3 := by
      have hcomm : ({x, y, z} : Finset α) = insert z {x, y} := by ext w; simp; tauto
      rw [hcomm]
      have h1 := hxy.1 z hz_not
      have h2 := M.rk_insert_le_add_one {x, y} z
      omega
    refine ⟨fun w hw => ?_, hrk3⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {x, y, z} := by
      rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {x, y, z}); omega
    have hcl_rk : M.rk (M.cl {x, y, z}) = 3 := by rw [M.rk_cl, hrk3]
    have hwx : w ≠ x := fun h => hw (by simp [h])
    have hwy : w ≠ y := fun h => hw (by simp [h])
    have hwz : w ≠ z := fun h => hw (by simp [h])
    rcases h_univ w with hwA | hwB | hwC' | hwP
    · have hL1sub : L₁ ⊆ M.cl {x, y, z} := by
        rw [(M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk
          (hL1_eq ▸ Finset.mem_union_left _ hxA) (hL1_eq ▸ Finset.mem_union_left _ hwA)]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hz_notL1 : z ∉ L₁ := by
        rw [hL1_eq]; intro h; rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hAC'_disj h hzC'
        · exact Finset.disjoint_left.mp hC'P_disj hzC' h
      have hH2sub : H₂ ⊆ M.cl {x, y, z} := by
        have h1 : M.cl (insert z L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂
          (Finset.insert_subset (hH2_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hzC')) Finset.inter_subset_left)
        have heq : M.cl (insert z L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) h1
          (by rw [M.rk_cl_insert_eq_succ hL1_flat hz_notL1, hL1_rk, hH₂_rk])
        rw [← heq]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) hL1sub)
      have heqH2 : H₂ = M.cl {x, y, z} := M.eq_of_subset_of_rk_eq hH₂ hH2sub (by omega)
      exact (Finset.mem_compl.mp hyB) (heqH2 ▸ M.subset_cl _ (by simp))
    · have hL2sub : L₂ ⊆ M.cl {x, y, z} := by
        rw [(M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk
          (hL2_eq ▸ Finset.mem_union_left _ hyB) (hL2_eq ▸ Finset.mem_union_left _ hwB)]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hz_notL2 : z ∉ L₂ := by
        rw [hL2_eq]; intro h; rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hBC'_disj h hzC'
        · exact Finset.disjoint_left.mp hC'P_disj hzC' h
      have hH1sub : H₁ ⊆ M.cl {x, y, z} := by
        have h1 : M.cl (insert z L₂) ⊆ H₁ := M.cl_subset_of_isFlat hH₁
          (Finset.insert_subset (hH1_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hzC')) Finset.inter_subset_left)
        have heq : M.cl (insert z L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) h1
          (by rw [M.rk_cl_insert_eq_succ hL2_flat hz_notL2, hL2_rk, hH₁_rk])
        rw [← heq]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) hL2sub)
      have heqH1 : H₁ = M.cl {x, y, z} := M.eq_of_subset_of_rk_eq hH₁ hH1sub (by omega)
      exact (Finset.mem_compl.mp hxA) (heqH1 ▸ M.subset_cl _ (by simp))
    · have hCsub : C ⊆ M.cl {x, y, z} := by
        rw [(M.unique_line_of_ne hS hwz.symm).2.2 C hC_flat hCrk
          (hC_eq ▸ Finset.mem_union_left _ hzC') (hC_eq ▸ Finset.mem_union_left _ hwC')]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hx_notC : x ∉ C := fun h => Finset.disjoint_left.mp hAC_disj hxA h
      have hH2sub : H₂ ⊆ M.cl {x, y, z} := by
        have h1 : M.cl (insert x C) ⊆ H₂ := M.cl_subset_of_isFlat hH₂
          (Finset.insert_subset (hA_sub_H2 hxA) Finset.inter_subset_right)
        have heq : M.cl (insert x C) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) h1
          (by rw [M.rk_cl_insert_eq_succ hC_flat hx_notC, hCrk, hH₂_rk])
        rw [← heq]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) hCsub)
      have heqH2 : H₂ = M.cl {x, y, z} := M.eq_of_subset_of_rk_eq hH₂ hH2sub (by omega)
      exact (Finset.mem_compl.mp hyB) (heqH2 ▸ M.subset_cl _ (by simp))
    · have hL1sub : L₁ ⊆ M.cl {x, y, z} := by
        rw [(M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk
          (hL1_eq ▸ Finset.mem_union_left _ hxA) (hL1_eq ▸ Finset.mem_union_right _ hwP)]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hz_notL1 : z ∉ L₁ := by
        rw [hL1_eq]; intro h; rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hAC'_disj h hzC'
        · exact Finset.disjoint_left.mp hC'P_disj hzC' h
      have hH2sub : H₂ ⊆ M.cl {x, y, z} := by
        have h1 : M.cl (insert z L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂
          (Finset.insert_subset (hH2_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hzC')) Finset.inter_subset_left)
        have heq : M.cl (insert z L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) h1
          (by rw [M.rk_cl_insert_eq_succ hL1_flat hz_notL1, hL1_rk, hH₂_rk])
        rw [← heq]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _)
          (Finset.insert_subset (M.subset_cl _ (by simp)) hL1sub)
      have heqH2 : H₂ = M.cl {x, y, z} := M.eq_of_subset_of_rk_eq hH₂ hH2sub (by omega)
      exact (Finset.mem_compl.mp hyB) (heqH2 ▸ M.subset_cl _ (by simp))
  have hL3_eq_set : M.slice M.botFlat Finset.univ 3 = insert H₁ (insert H₂ (insert H₃ T_ABC)) := by
    ext H
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
      true_and, Finset.mem_insert, Finset.mem_image, Finset.mem_product, T_ABC]
    constructor
    · rintro ⟨hH, hrkH⟩
      by_cases hH1 : H = H₁; · exact Or.inl hH1
      by_cases hH2 : H = H₂; · exact Or.inr (Or.inl hH2)
      by_cases hH3 : H = H₃; · exact Or.inr (Or.inr (Or.inl hH3))
      right; right; right
      have hnotL1 : ¬ (L₁ ⊆ H) := fun hsub => by
        have hne : L₁ ≠ H := fun heq => by rw [← heq] at hrkH; omega
        obtain ⟨w, hwH, hwL1⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hsub h))
        rcases h_univ w with hwA | hwB | hwC' | hwP
        · exact hwL1 (hL1_eq ▸ Finset.mem_union_left _ hwA)
        · have hsub3 : M.cl (insert w L₁) ⊆ H₃ := M.cl_subset_of_isFlat hH₃
            (Finset.insert_subset (M.subset_cl _ (Finset.mem_union_right _ hwB)) Finset.inter_subset_right)
          have heq3 : M.cl (insert w L₁) = H₃ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub3
            (by rw [M.rk_cl_insert_eq_succ hL1_flat hwL1, hL1_rk, hH₃_rk])
          have h3H : H₃ ⊆ H := heq3 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hsub)
          exact hH3 (M.eq_of_subset_of_rk_eq hH₃ h3H (by omega)).symm
        · have hsub2 : M.cl (insert w L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂
            (Finset.insert_subset (hH2_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hwC')) Finset.inter_subset_left)
          have heq2 : M.cl (insert w L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
            (by rw [M.rk_cl_insert_eq_succ hL1_flat hwL1, hL1_rk, hH₂_rk])
          have h2H : H₂ ⊆ H := heq2 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hsub)
          exact hH2 (M.eq_of_subset_of_rk_eq hH₂ h2H (by omega)).symm
        · exact hwL1 (hL1_eq ▸ Finset.mem_union_right _ hwP)
      have hnotL2 : ¬ (L₂ ⊆ H) := fun hsub => by
        have hne : L₂ ≠ H := fun heq => by rw [← heq] at hrkH; omega
        obtain ⟨w, hwH, hwL2⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hsub h))
        rcases h_univ w with hwA | hwB | hwC' | hwP
        · have hsub3 : M.cl (insert w L₂) ⊆ H₃ := M.cl_subset_of_isFlat hH₃
            (Finset.insert_subset (M.subset_cl _ (Finset.mem_union_left _ hwA)) Finset.inter_subset_right)
          have heq3 : M.cl (insert w L₂) = H₃ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub3
            (by rw [M.rk_cl_insert_eq_succ hL2_flat hwL2, hL2_rk, hH₃_rk])
          have h3H : H₃ ⊆ H := heq3 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hsub)
          exact hH3 (M.eq_of_subset_of_rk_eq hH₃ h3H (by omega)).symm
        · exact hwL2 (hL2_eq ▸ Finset.mem_union_left _ hwB)
        · have hsub1 : M.cl (insert w L₂) ⊆ H₁ := M.cl_subset_of_isFlat hH₁
            (Finset.insert_subset (hH1_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hwC')) Finset.inter_subset_left)
          have heq1 : M.cl (insert w L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub1
            (by rw [M.rk_cl_insert_eq_succ hL2_flat hwL2, hL2_rk, hH₁_rk])
          have h1H : H₁ ⊆ H := heq1 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hsub)
          exact hH1 (M.eq_of_subset_of_rk_eq hH₁ h1H (by omega)).symm
        · exact hwL2 (hL2_eq ▸ Finset.mem_union_right _ hwP)
      have hnotC : ¬ (C ⊆ H) := fun hsub => by
        have hne : C ≠ H := fun heq => by rw [← heq] at hrkH; omega
        obtain ⟨w, hwH, hwC⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hsub h))
        rcases h_univ w with hwA | hwB | hwC' | hwP
        · have hsub2 : M.cl (insert w C) ⊆ H₂ := M.cl_subset_of_isFlat hH₂
            (Finset.insert_subset (hA_sub_H2 hwA) Finset.inter_subset_right)
          have heq2 : M.cl (insert w C) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
            (by rw [M.rk_cl_insert_eq_succ hC_flat hwC, hCrk, hH₂_rk])
          have h2H : H₂ ⊆ H := heq2 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hsub)
          exact hH2 (M.eq_of_subset_of_rk_eq hH₂ h2H (by omega)).symm
        · have hsub1 : M.cl (insert w C) ⊆ H₁ := M.cl_subset_of_isFlat hH₁
            (Finset.insert_subset (hB_sub_H1 hwB) Finset.inter_subset_left)
          have heq1 : M.cl (insert w C) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub1
            (by rw [M.rk_cl_insert_eq_succ hC_flat hwC, hCrk, hH₁_rk])
          have h1H : H₁ ⊆ H := heq1 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hsub)
          exact hH1 (M.eq_of_subset_of_rk_eq hH₁ h1H (by omega)).symm
        · exact hwC (hC_eq ▸ Finset.mem_union_left _ hwC')
        · exact hwC (hC_eq ▸ Finset.mem_union_right _ hwP)
      have hcap_le1 : ∀ LX : Finset α, M.IsFlat LX → M.rk LX = 2 → ¬ (LX ⊆ H) → (H ∩ LX).card ≤ 1 := by
        intro LX hLX hrLX hnot
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H ∩ LX).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have hLXeq := (M.unique_line_of_ne hS huv).2.2 LX hLX hrLX hu1.2 hv1.2
        exact hnot (hLXeq ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hu1.1 (Finset.singleton_subset_iff.mpr hv1.1)))
      have hcL1 := hcap_le1 L₁ hL1_flat hL1_rk hnotL1
      have hcL2 := hcap_le1 L₂ hL2_flat hL2_rk hnotL2
      have hcC := hcap_le1 C hC_flat hCrk hnotC
      have hHcard3 : 3 ≤ H.card := hrkH ▸ M.rk_le_card H
      have hHP : Disjoint H P := by
        refine Finset.disjoint_left.mpr fun p hpH hpP => ?_
        have hHsubP : H ⊆ P := fun u huH => by
          by_cases hup : u = p
          · exact hup ▸ hpP
          · exfalso
            rcases h_univ u with huA | huB | huC' | huP
            · have hsub : ({p, u} : Finset α) ⊆ H ∩ L₁ := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact Finset.mem_inter.mpr ⟨hpH, hL1_eq ▸ Finset.mem_union_right _ hpP⟩
                · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, hL1_eq ▸ Finset.mem_union_left _ huA⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hup)] at this; omega
            · have hsub : ({p, u} : Finset α) ⊆ H ∩ L₂ := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact Finset.mem_inter.mpr ⟨hpH, hL2_eq ▸ Finset.mem_union_right _ hpP⟩
                · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, hL2_eq ▸ Finset.mem_union_left _ huB⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hup)] at this; omega
            · have hsub : ({p, u} : Finset α) ⊆ H ∩ C := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact Finset.mem_inter.mpr ⟨hpH, hC_eq ▸ Finset.mem_union_right _ hpP⟩
                · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, hC_eq ▸ Finset.mem_union_left _ huC'⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hup)] at this; omega
            · have hsub : ({p, u} : Finset α) ⊆ P := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hpP
                · rw [Finset.mem_singleton.mp hz]; exact huP
              have := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hup)] at this; omega
        have := Finset.card_le_card hHsubP; omega
      have hH_part : H = (H ∩ A) ∪ (H ∩ B) ∪ (H ∩ C') := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro huH
          rcases h_univ u with huA | huB | huC' | huP
          · exact Or.inl (Or.inl ⟨huH, huA⟩)
          · exact Or.inl (Or.inr ⟨huH, huB⟩)
          · exact Or.inr ⟨huH, huC'⟩
          · exact (Finset.disjoint_left.mp hHP huH huP).elim
        · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
      have hcA : (H ∩ A).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (by rw [hL1_eq]; exact Finset.subset_union_left))) hcL1
      have hcB : (H ∩ B).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (by rw [hL2_eq]; exact Finset.subset_union_left))) hcL2
      have hcC' : (H ∩ C').card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (by rw [hC_eq]; exact Finset.subset_union_left))) hcC
      have hsum3 : H.card ≤ (H ∩ A).card + (H ∩ B).card + (H ∩ C').card := by
        calc H.card = ((H ∩ A) ∪ (H ∩ B) ∪ (H ∩ C')).card := by rw [← hH_part]
          _ ≤ ((H ∩ A) ∪ (H ∩ B)).card + (H ∩ C').card := Finset.card_union_le _ _
          _ ≤ (H ∩ A).card + (H ∩ B).card + (H ∩ C').card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (H ∩ A).card = 1)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (H ∩ B).card = 1)
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : (H ∩ C').card = 1)
      have hx1 := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
      have hy1 := Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)
      have hz1 := Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)
      refine ⟨((x, y), z), ⟨⟨hx1.2, hy1.2⟩, hz1.2⟩, ?_⟩
      dsimp only
      have hf := htriple_flat x hx1.2 y hy1.2 z hz1.2
      exact M.eq_of_subset_of_rk_eq hf.1
        (Finset.insert_subset hx1.1 (Finset.insert_subset hy1.1 (Finset.singleton_subset_iff.mpr hz1.1))) (by rw [hf.2, hrkH])
    · rintro (rfl | rfl | rfl | ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hxA, hyB⟩, hzC'⟩, rfl⟩)
      · exact ⟨hH₁, hH₁_rk⟩
      · exact ⟨hH₂, hH₂_rk⟩
      · exact ⟨hH₃, hH₃_rk⟩
      · exact htriple_flat x hxA y hyB z hzC'
  -- Now evaluate `W₃`, `∑ |H|`, and `∑ (|L| - 1)` cleanly!
  set a : ℕ := A.card
  set b : ℕ := B.card
  set c' : ℕ := C'.card
  set ε : ℕ := P.card
  have ha2 : 2 ≤ a := hArk ▸ M.rk_le_card A
  have hb2 : 2 ≤ b := hBrk ▸ M.rk_le_card B
  have hc'2 : 2 ≤ c' := hC'_rk.trans (M.rk_le_card C')
  -- Pairwise disjointness & injectivity of edge/triple families.
  have hinj_pair : ∀ (X Y : Finset α), Disjoint X Y →
      Set.InjOn (fun p : α × α => ({p.1, p.2} : Finset α)) ((X ×ˢ Y : Finset (α × α)) : Set (α × α)) := by
    intro X Y hd ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    dsimp only at heq
    have h1 := Finset.mem_product.mp hp₁; have h2 := Finset.mem_product.mp hp₂
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ex : x₁ = x₂ := by
      rcases Finset.mem_insert.mp hx1 with rfl | h
      · rfl
      · exact (Finset.disjoint_left.mp hd h1.1 (Finset.mem_singleton.mp h ▸ h2.2)).elim
    have ey : y₁ = y₂ := by
      rcases Finset.mem_insert.mp hy1 with h | h
      · exact (Finset.disjoint_left.mp hd (h ▸ h2.1) h1.2).elim
      · exact Finset.mem_singleton.mp h
    exact Prod.ext ex ey
  have hdisj_AB_BC : Disjoint E_AB E_BC := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨y', z⟩, hp2, heq⟩
    have hx : x ∈ ({y', z} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
    · exact Finset.disjoint_left.mp hAC'_disj (Finset.mem_product.mp hp1).1 (Finset.mem_singleton.mp h ▸ (Finset.mem_product.mp hp2).2)
  have hdisj_AB_CA : Disjoint E_AB E_CA := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨x', z⟩, hp2, heq⟩
    have hy : y ∈ ({x', z} : Finset α) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_product.mp hp2).1 (Finset.mem_product.mp hp1).2
    · exact Finset.disjoint_left.mp hBC'_disj (Finset.mem_product.mp hp1).2 (Finset.mem_singleton.mp h ▸ (Finset.mem_product.mp hp2).2)
  have hdisj_BC_CA : Disjoint E_BC E_CA := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨y, z⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨x, z'⟩, hp2, heq⟩
    have hy : y ∈ ({x, z'} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_product.mp hp2).1 (Finset.mem_product.mp hp1).1
    · exact Finset.disjoint_left.mp hBC'_disj (Finset.mem_product.mp hp1).1 (Finset.mem_singleton.mp h ▸ (Finset.mem_product.mp hp2).2)
  have hL1_not_E : L₁ ∉ E_AB ∪ E_BC ∪ E_CA := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_BC, E_CA]
    rintro ((⟨⟨x, y⟩, ⟨_, hyB⟩, heq⟩ | ⟨⟨y, z⟩, ⟨hyB, _⟩, heq⟩) | ⟨⟨x, z⟩, ⟨_, hzC'⟩, heq⟩)
    · have : y ∈ L₁ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hL1_eq] at this; rcases Finset.mem_union.mp this with h | h
      · exact Finset.disjoint_left.mp hAB_disj h hyB
      · exact Finset.disjoint_left.mp hBP_disj hyB h
    · have : y ∈ L₁ := heq ▸ Finset.mem_insert_self _ _
      rw [hL1_eq] at this; rcases Finset.mem_union.mp this with h | h
      · exact Finset.disjoint_left.mp hAB_disj h hyB
      · exact Finset.disjoint_left.mp hBP_disj hyB h
    · have : z ∈ L₁ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hL1_eq] at this; rcases Finset.mem_union.mp this with h | h
      · exact Finset.disjoint_left.mp hAC'_disj h hzC'
      · exact Finset.disjoint_left.mp hC'P_disj hzC' h
  have hL2_not_E : L₂ ∉ E_AB ∪ E_BC ∪ E_CA := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_BC, E_CA]
    rintro ((⟨⟨x, y⟩, ⟨hxA, _⟩, heq⟩ | ⟨⟨y, z⟩, ⟨_, hzC'⟩, heq⟩) | ⟨⟨x, z⟩, ⟨hxA, _⟩, heq⟩)
    · have : x ∈ L₂ := heq ▸ Finset.mem_insert_self _ _
      rw [hL2_eq] at this; rcases Finset.mem_union.mp this with h | h
      · exact Finset.disjoint_left.mp hAB_disj hxA h
      · exact Finset.disjoint_left.mp hAP_disj hxA h
    · have : z ∈ L₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hL2_eq] at this; rcases Finset.mem_union.mp this with h | h
      · exact Finset.disjoint_left.mp hBC'_disj h hzC'
      · exact Finset.disjoint_left.mp hC'P_disj hzC' h
    · have : x ∈ L₂ := heq ▸ Finset.mem_insert_self _ _
      rw [hL2_eq] at this; rcases Finset.mem_union.mp this with h | h
      · exact Finset.disjoint_left.mp hAB_disj hxA h
      · exact Finset.disjoint_left.mp hAP_disj hxA h
  have hC_not_E : C ∉ E_AB ∪ E_BC ∪ E_CA := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_BC, E_CA]
    rintro ((⟨⟨x, y⟩, ⟨hxA, _⟩, heq⟩ | ⟨⟨y, z⟩, ⟨hyB, _⟩, heq⟩) | ⟨⟨x, z⟩, ⟨hxA, _⟩, heq⟩)
    · exact Finset.disjoint_left.mp hAC_disj hxA (heq ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hBC_disj hyB (heq ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hAC_disj hxA (heq ▸ Finset.mem_insert_self _ _)
  have hL1_ne_L2 : L₁ ≠ L₂ := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    have : x ∈ L₂ := h ▸ (hL1_eq ▸ Finset.mem_union_left _ hx)
    rw [hL2_eq] at this; rcases Finset.mem_union.mp this with h1 | h1
    · exact Finset.disjoint_left.mp hAB_disj hx h1
    · exact Finset.disjoint_left.mp hAP_disj hx h1
  have hL1_ne_C : L₁ ≠ C := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    exact Finset.disjoint_left.mp hAC_disj hx (h ▸ (hL1_eq ▸ Finset.mem_union_left _ hx))
  have hL2_ne_C : L₂ ≠ C := fun h => by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < b)
    exact Finset.disjoint_left.mp hBC_disj hy (h ▸ (hL2_eq ▸ Finset.mem_union_left _ hy))
  have hH1_ne_H2 : H₁ ≠ H₂ := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    exact (Finset.mem_compl.mp hx) (h ▸ hA_sub_H2 hx)
  have hH1_ne_H3 : H₁ ≠ H₃ := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    exact (Finset.mem_compl.mp hx) (h ▸ M.subset_cl _ (Finset.mem_union_left _ hx))
  have hH2_ne_H3 : H₂ ≠ H₃ := fun h => by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < b)
    exact (Finset.mem_compl.mp hy) (h ▸ M.subset_cl _ (Finset.mem_union_right _ hy))
  have hH1_not_T : H₁ ∉ T_ABC := by
    intro h; rcases Finset.mem_image.mp h with ⟨⟨⟨x, y⟩, z⟩, ht, heq⟩
    dsimp only at heq
    have h1 := Finset.mem_product.mp ht; have h2 := Finset.mem_product.mp h1.1
    exact (Finset.mem_compl.mp h2.1) (heq ▸ Finset.mem_insert_self _ _)
  have hH2_not_T : H₂ ∉ T_ABC := by
    intro h; rcases Finset.mem_image.mp h with ⟨⟨⟨x, y⟩, z⟩, ht, heq⟩
    dsimp only at heq
    have h1 := Finset.mem_product.mp ht; have h2 := Finset.mem_product.mp h1.1
    exact (Finset.mem_compl.mp h2.2) (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hH3_not_T : H₃ ∉ T_ABC := by
    intro h; rcases Finset.mem_image.mp h with ⟨⟨⟨x, y⟩, z⟩, ht, heq⟩
    dsimp only at heq
    have h1 := Finset.mem_product.mp ht
    exact (Finset.mem_compl.mp (hC'_eq ▸ h1.2)) (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hT_inj : Set.InjOn (fun t : (α × α) × α => ({t.1.1, t.1.2, t.2} : Finset α))
      ((((A ×ˢ B) ×ˢ C') : Finset ((α × α) × α)) : Set ((α × α) × α)) := by
    rintro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
    dsimp only at heq
    have h1' := Finset.mem_product.mp h1; have h1'' := Finset.mem_product.mp h1'.1
    have h2' := Finset.mem_product.mp h2; have h2'' := Finset.mem_product.mp h2'.1
    have hx : x₁ = x₂ := by
      have hm : x₁ ∈ ({x₂, y₂, z₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp hAB_disj h1''.1 h2''.2).elim
      · exact (Finset.disjoint_left.mp hAC'_disj h1''.1 h2'.2).elim
    have hy : y₁ = y₂ := by
      have hm : y₁ ∈ ({x₂, y₂, z₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp hAB_disj h2''.1 h1''.2).elim
      · rfl
      · exact (Finset.disjoint_left.mp hBC'_disj h1''.2 h2'.2).elim
    have hz : z₁ = z₂ := by
      have hm : z₁ ∈ ({x₂, y₂, z₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp hAC'_disj h2''.1 h1'.2).elim
      · exact (Finset.disjoint_left.mp hBC'_disj h2''.2 h1'.2).elim
      · rfl
    exact Prod.ext (Prod.ext hx hy) hz
  have hsum_pair_gen : ∀ (X Y : Finset α), Disjoint X Y →
      ∑ L ∈ (X ×ˢ Y).image (fun p => ({p.1, p.2} : Finset α)), ((L.card : ℤ) - 1) =
        (X.card : ℤ) * (Y.card : ℤ) := by
    intro X Y hd
    rw [Finset.sum_image (hinj_pair X Y hd)]
    calc ∑ p ∈ X ×ˢ Y, ((({p.1, p.2} : Finset α).card : ℤ) - 1)
          = ∑ _p ∈ X ×ˢ Y, (1 : ℤ) := Finset.sum_congr rfl fun ⟨x, y⟩ hp => by
            have hne : x ≠ y := fun h => Finset.disjoint_left.mp hd (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)
            rw [Finset.card_pair hne]; norm_num
      _ = (X.card : ℤ) * (Y.card : ℤ) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have hL1_card : L₁.card = a + ε := by rw [hL1_eq, Finset.card_union_of_disjoint hAP_disj]
  have hL2_card : L₂.card = b + ε := by rw [hL2_eq, Finset.card_union_of_disjoint hBP_disj]
  have hC_card : C.card = c' + ε := by rw [hC_eq, Finset.card_union_of_disjoint hC'P_disj]
  have hH1_card : H₁.card = b + c' + ε := by
    rw [hH1_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBP_disj, hC'P_disj⟩),
      Finset.card_union_of_disjoint hBC'_disj]
  have hH2_card : H₂.card = a + c' + ε := by
    rw [hH2_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAP_disj, hC'P_disj⟩),
      Finset.card_union_of_disjoint hAC'_disj]
  have hH3_card : H₃.card = a + b + ε := by
    rw [hH3_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAP_disj, hBP_disj⟩),
      Finset.card_union_of_disjoint hAB_disj]
  have hz1 : M.zPoly.coeff 1 = 3 + (a : ℤ) * (b : ℤ) * (c' : ℤ) := by
    rw [M.z1_eq_W3_of_isSimple hS hr, hL3_eq_set,
      Finset.card_insert_of_notMem (by simp [hH1_ne_H2, hH1_ne_H3, hH1_not_T]),
      Finset.card_insert_of_notMem (by simp [hH2_ne_H3, hH2_not_T]),
      Finset.card_insert_of_notMem hH3_not_T,
      Finset.card_image_of_injOn hT_inj, Finset.card_product, Finset.card_product]
    push_cast; ring
  have hsumL : ∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1) =
      (a : ℤ) + (b : ℤ) + (c' : ℤ) + 3 * (ε : ℤ) - 3 +
        (a : ℤ) * (b : ℤ) + (b : ℤ) * (c' : ℤ) + (c' : ℤ) * (a : ℤ) := by
    rw [hL2_eq_set,
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hL1_ne_L2, hL1_ne_C, hL1_not_E⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hL2_ne_C, hL2_not_E⟩),
      Finset.sum_insert hC_not_E,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_AB_CA, hdisj_BC_CA⟩),
      Finset.sum_union hdisj_AB_BC,
      hsum_pair_gen A B hAB_disj, hsum_pair_gen B C' hBC'_disj, hsum_pair_gen A C' hAC'_disj,
      hL1_card, hL2_card, hC_card]
    push_cast; ring
  have hsumH : ∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ) =
      2 * ((a : ℤ) + (b : ℤ) + (c' : ℤ)) + 3 * (ε : ℤ) + 3 * (a : ℤ) * (b : ℤ) * (c' : ℤ) := by
    rw [hL3_eq_set,
      Finset.sum_insert (by simp [hH1_ne_H2, hH1_ne_H3, hH1_not_T]),
      Finset.sum_insert (by simp [hH2_ne_H3, hH2_not_T]),
      Finset.sum_insert hH3_not_T,
      Finset.sum_image hT_inj, hH1_card, hH2_card, hH3_card]
    have hTsum : ∑ t ∈ (A ×ˢ B) ×ˢ C', (({t.1.1, t.1.2, t.2} : Finset α).card : ℤ) =
        3 * ((a : ℤ) * (b : ℤ) * (c' : ℤ)) := by
      calc ∑ t ∈ (A ×ˢ B) ×ˢ C', (({t.1.1, t.1.2, t.2} : Finset α).card : ℤ)
            = ∑ _t ∈ (A ×ˢ B) ×ˢ C', (3 : ℤ) := Finset.sum_congr rfl fun ⟨⟨x, y⟩, z⟩ ht => by
              have h1 := Finset.mem_product.mp ht; have h2 := Finset.mem_product.mp h1.1
              have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hAB_disj h2.1 (h ▸ h2.2)
              have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hAC'_disj h2.1 (h ▸ h1.2)
              have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hBC'_disj h2.2 (h ▸ h1.2)
              rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]; norm_num
        _ = 3 * ((a : ℤ) * (b : ℤ) * (c' : ℤ)) := by
              rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    rw [hTsum]; push_cast; ring
  have hz2 : M.zPoly.coeff 2 = 3 + ((a : ℤ) + (b : ℤ) + (c' : ℤ)) -
      ((a : ℤ) * (b : ℤ) + (b : ℤ) * (c' : ℤ) + (c' : ℤ) * (a : ℤ)) +
      3 * (a : ℤ) * (b : ℤ) * (c' : ℤ) := by
    rw [M.z2_eq_f13_sub_lines_of_isSimple hS hr, hsumH, hsumL]; ring
  rw [hz1, hz2]
  exact disc_caseA1_alg a b c' ha2 hb2 hc'2

/-- Unified Subcase A2 (`rk(A ∪ B) = 4`): handles all `ε₁, ε₂ ∈ {0, 1}` simultaneously
and proves `Δ₄(M) ≥ 28 ≥ 8`. -/
private lemma disc_caseA2_ge_eight (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    (hconn : M.IsConnected)
    {H₁ H₂ : Finset α} (hH₁ : M.IsFlat H₁) (hH₂ : M.IsFlat H₂)
    (hH₁_rk : M.rk H₁ = 3) (hH₂_rk : M.rk H₂ = 3)
    (hU12 : H₁ ∪ H₂ = Finset.univ) (hCrk : M.rk (H₁ ∩ H₂) = 2)
    (hArk : M.rk H₁ᶜ = 2) (hBrk : M.rk H₂ᶜ = 2)
    (hABrk : M.rk (H₁ᶜ ∪ H₂ᶜ) = 4) :
    8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  set C := H₁ ∩ H₂
  set A := H₁ᶜ
  set B := H₂ᶜ
  set L₁ := M.cl A
  set L₂ := M.cl B
  have hC_flat : M.IsFlat C := M.isFlat_inter hH₁ hH₂
  have hL1_flat : M.IsFlat L₁ := M.isFlat_cl A
  have hL2_flat : M.IsFlat L₂ := M.isFlat_cl B
  have hL1_rk : M.rk L₁ = 2 := by rw [M.rk_cl, hArk]
  have hL2_rk : M.rk L₂ = 2 := by rw [M.rk_cl, hBrk]
  have hA_sub_H2 : A ⊆ H₂ := fun x hx => by
    rcases Finset.mem_union.mp (hU12 ▸ Finset.mem_univ x) with h | h
    · exact ((Finset.mem_compl.mp hx) h).elim
    · exact h
  have hB_sub_H1 : B ⊆ H₁ := fun x hx => by
    rcases Finset.mem_union.mp (hU12 ▸ Finset.mem_univ x) with h | h
    · exact h
    · exact ((Finset.mem_compl.mp hx) h).elim
  have hL1_sub_H2 : L₁ ⊆ H₂ := M.cl_subset_of_isFlat hH₂ hA_sub_H2
  have hL2_sub_H1 : L₂ ⊆ H₁ := M.cl_subset_of_isFlat hH₁ hB_sub_H1
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
    (Finset.mem_compl.mp hxA) (hB_sub_H1 hxB)
  have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC =>
    (Finset.mem_compl.mp hxA) (Finset.mem_inter.mp hxC).1
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (Finset.mem_compl.mp hxB) (Finset.mem_inter.mp hxC).2
  set P₁ := L₁ ∩ C
  set P₂ := L₂ ∩ C
  have hL1_eq : L₁ = A ∪ P₁ := by
    ext x; simp only [Finset.mem_union, P₁, Finset.mem_inter]
    constructor
    · intro hxL1
      by_cases hx1 : x ∈ H₁
      · exact Or.inr ⟨hxL1, Finset.mem_inter.mpr ⟨hx1, hL1_sub_H2 hxL1⟩⟩
      · exact Or.inl (Finset.mem_compl.mpr hx1)
    · rintro (hxA | ⟨hxL1, _⟩)
      · exact M.subset_cl A hxA
      · exact hxL1
  have hL2_eq : L₂ = B ∪ P₂ := by
    ext x; simp only [Finset.mem_union, P₂, Finset.mem_inter]
    constructor
    · intro hxL2
      by_cases hx2 : x ∈ H₂
      · exact Or.inr ⟨hxL2, Finset.mem_inter.mpr ⟨hL2_sub_H1 hxL2, hx2⟩⟩
      · exact Or.inl (Finset.mem_compl.mpr hx2)
    · rintro (hxB | ⟨hxL2, _⟩)
      · exact M.subset_cl B hxB
      · exact hxL2
  have hL1L2_disj : Disjoint L₁ L₂ := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    have hsub := M.rk_submod L₁ L₂
    have hAB_sub : A ∪ B ⊆ L₁ ∪ L₂ := Finset.union_subset_union (M.subset_cl A) (M.subset_cl B)
    have hge4 : 4 ≤ M.rk (L₁ ∪ L₂) := hABrk ▸ M.rk_mono hAB_sub
    have hge1 : 1 ≤ M.rk (L₁ ∩ L₂) := by
      have := M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hp1, hp2⟩))
      rwa [M.rk_singleton_of_isSimple hS p] at this
    omega
  have hP1P2_disj : Disjoint P₁ P₂ :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hL1L2_disj
  have hP1_le1 : P₁.card ≤ 1 := by
    have hne : L₁ ≠ C := fun h => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hArk ▸ M.rk_le_card A; omega : 0 < A.card)
      exact Finset.disjoint_left.mp hAC_disj hx (h ▸ M.subset_cl A hx)
    exact M.card_inter_le_one_of_ne_lines hS hL1_flat hC_flat hL1_rk hCrk hne
  have hP2_le1 : P₂.card ≤ 1 := by
    have hne : L₂ ≠ C := fun h => by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hBrk ▸ M.rk_le_card B; omega : 0 < B.card)
      exact Finset.disjoint_left.mp hBC_disj hy (h ▸ M.subset_cl B hy)
    exact M.card_inter_le_one_of_ne_lines hS hL2_flat hC_flat hL2_rk hCrk hne
  set C₀ := C \ (P₁ ∪ P₂)
  have hC_part : C = C₀ ∪ P₁ ∪ P₂ := by
    ext x; simp only [C₀, P₁, P₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hC0_pos : 1 ≤ C₀.card := by
    by_contra h0
    have hC0e : C₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hL12_u : L₁ ∪ L₂ = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hx1 : x ∈ H₁
      · by_cases hx2 : x ∈ H₂
        · have hxC : x ∈ C := Finset.mem_inter.mpr ⟨hx1, hx2⟩
          rw [hC_part, hC0e, Finset.empty_union] at hxC
          rcases Finset.mem_union.mp hxC with h | h
          · exact Or.inl (Finset.mem_inter.mp h).1
          · exact Or.inr (Finset.mem_inter.mp h).1
        · exact Or.inr (M.subset_cl B (Finset.mem_compl.mpr hx2))
      · exact Or.inl (M.subset_cl A (Finset.mem_compl.mpr hx1))
    have hL2c : L₂ = L₁ᶜ := by
      ext x; simp only [Finset.mem_compl]
      constructor
      · intro hx2 hx1; exact Finset.disjoint_left.mp hL1L2_disj hx1 hx2
      · intro hx1; rcases Finset.mem_union.mp (hL12_u ▸ Finset.mem_univ x) with h | h
        · exact (hx1 h).elim
        · exact h
    have h1 : 1 ≤ L₁.card := by have := hL1_rk ▸ M.rk_le_card L₁; omega
    have h2 : 1 ≤ L₁ᶜ.card := by rw [← hL2c]; have := hL2_rk ▸ M.rk_le_card L₂; omega
    have hsep := hconn L₁ h1 h2
    rw [← hL2c] at hsep; omega
  have h_univ : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ P₁ ∨ x ∈ P₂ ∨ x ∈ C₀ := fun x => by
    by_cases hx1 : x ∈ H₁
    · by_cases hx2 : x ∈ H₂
      · have hxC : x ∈ C := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [hC_part] at hxC
        rcases Finset.mem_union.mp hxC with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Finset.mem_compl.mpr hx2))
    · exact Or.inl (Finset.mem_compl.mpr hx1)
  -- Useful pairwise disjointness facts.
  have hAP1 : Disjoint A P₁ := Disjoint.mono_right Finset.inter_subset_right hAC_disj
  have hAP2 : Disjoint A P₂ := Disjoint.mono_right Finset.inter_subset_right hAC_disj
  have hAC0 : Disjoint A C₀ := Disjoint.mono_right Finset.sdiff_subset hAC_disj
  have hBP1 : Disjoint B P₁ := Disjoint.mono_right Finset.inter_subset_right hBC_disj
  have hBP2 : Disjoint B P₂ := Disjoint.mono_right Finset.inter_subset_right hBC_disj
  have hBC0 : Disjoint B C₀ := Disjoint.mono_right Finset.sdiff_subset hBC_disj
  have hC0P1 : Disjoint C₀ P₁ := Disjoint.mono_right Finset.subset_union_left Finset.sdiff_disjoint
  have hC0P2 : Disjoint C₀ P₂ := Disjoint.mono_right Finset.subset_union_right Finset.sdiff_disjoint
  have hH2_eq : H₂ = A ∪ C := by
    ext x; simp only [Finset.mem_union, C, Finset.mem_inter]
    constructor
    · intro hx2; by_cases hx1 : x ∈ H₁
      · exact Or.inr ⟨hx1, hx2⟩
      · exact Or.inl (Finset.mem_compl.mpr hx1)
    · rintro (hxA | ⟨_, hx2⟩); exact hA_sub_H2 hxA; exact hx2
  have hH1_eq : H₁ = B ∪ C := by
    ext x; simp only [Finset.mem_union, C, Finset.mem_inter]
    constructor
    · intro hx1; by_cases hx2 : x ∈ H₂
      · exact Or.inr ⟨hx1, hx2⟩
      · exact Or.inl (Finset.mem_compl.mpr hx2)
    · rintro (hxB | ⟨hx1, _⟩); exact hB_sub_H1 hxB; exact hx1
  -- All 2-point lines in A2: `A × B`, `A × (C \ P₁)`, `B × (C \ P₂)`.
  have hAB_flat : ∀ x ∈ A, ∀ y ∈ B, M.IsFlat ({x, y} : Finset α) ∧ M.rk ({x, y} : Finset α) = 2 := by
    intro x hxA y hyB
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hAB_disj hxA (h ▸ hyB)
    have hrk2 := M.rk_pair_of_isSimple hS hxy
    refine ⟨fun w hw => ?_, hrk2⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {x, y} := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {x, y}); omega
    have hwx : w ≠ x := fun h => hw (by simp [h])
    have hwy : w ≠ y := fun h => hw (by simp [h])
    rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
    · have hL1eq := (M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk (M.subset_cl A hxA) (M.subset_cl A hwA)
      have hsub : L₁ ⊆ M.cl {x, y} := hL1eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL1_flat hsub (by rw [hL1_rk, M.rk_cl, hrk2])
      exact (Finset.mem_compl.mp hyB) (hL1_sub_H2 (heq ▸ M.subset_cl _ (by simp)))
    · have hL2eq := (M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk (M.subset_cl B hyB) (M.subset_cl B hwB)
      have hsub : L₂ ⊆ M.cl {x, y} := hL2eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL2_flat hsub (by rw [hL2_rk, M.rk_cl, hrk2])
      exact (Finset.mem_compl.mp hxA) (hL2_sub_H1 (heq ▸ M.subset_cl _ (by simp)))
    · have hL1eq := (M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk (M.subset_cl A hxA) (Finset.mem_inter.mp hwP1).1
      have hsub : L₁ ⊆ M.cl {x, y} := hL1eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL1_flat hsub (by rw [hL1_rk, M.rk_cl, hrk2])
      exact (Finset.mem_compl.mp hyB) (hL1_sub_H2 (heq ▸ M.subset_cl _ (by simp)))
    · have hL2eq := (M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk (M.subset_cl B hyB) (Finset.mem_inter.mp hwP2).1
      have hsub : L₂ ⊆ M.cl {x, y} := hL2eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL2_flat hsub (by rw [hL2_rk, M.rk_cl, hrk2])
      exact (Finset.mem_compl.mp hxA) (hL2_sub_H1 (heq ▸ M.subset_cl _ (by simp)))
    · have hwH2 : w ∈ H₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwC0).1).2
      have hcl_eq : M.cl {x, w} = M.cl {x, y} := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
        (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl)))
        (by rw [M.rk_cl, M.rk_cl, M.rk_pair_of_isSimple hS hwx.symm, hrk2])
      have hsubH2 : M.cl {x, y} ⊆ H₂ := hcl_eq ▸ M.cl_subset_of_isFlat hH₂
        (Finset.insert_subset (hA_sub_H2 hxA) (Finset.singleton_subset_iff.mpr hwH2))
      exact (Finset.mem_compl.mp hyB) (hsubH2 (M.subset_cl _ (by simp)))
  have hAC_flat : ∀ x ∈ A, ∀ z ∈ C \ P₁, M.IsFlat ({x, z} : Finset α) ∧ M.rk ({x, z} : Finset α) = 2 := by
    intro x hxA z hz
    have hzC := (Finset.mem_sdiff.mp hz).1; have hzP1 := (Finset.mem_sdiff.mp hz).2
    have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hAC_disj hxA (h ▸ hzC)
    have hrk2 := M.rk_pair_of_isSimple hS hxz
    refine ⟨fun w hw => ?_, hrk2⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {x, z} := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {x, z}); omega
    have hwH2 : w ∈ H₂ := M.cl_subset_of_isFlat hH₂
      (Finset.insert_subset (hA_sub_H2 hxA) (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hzC).2)) hw_cl
    have hwx : w ≠ x := fun h => hw (by simp [h])
    have hwz : w ≠ z := fun h => hw (by simp [h])
    rw [hH2_eq] at hwH2
    rcases Finset.mem_union.mp hwH2 with hwA | hwC
    · have hL1eq := (M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk (M.subset_cl A hxA) (M.subset_cl A hwA)
      have hsub : L₁ ⊆ M.cl {x, z} := hL1eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL1_flat hsub (by rw [hL1_rk, M.rk_cl, hrk2])
      exact hzP1 (Finset.mem_inter.mpr ⟨heq ▸ M.subset_cl _ (by simp), hzC⟩)
    · have hCeq := (M.unique_line_of_ne hS hwz.symm).2.2 C hC_flat hCrk hzC hwC
      have hsub : C ⊆ M.cl {x, z} := hCeq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hC_flat hsub (by rw [hCrk, M.rk_cl, hrk2])
      exact Finset.disjoint_left.mp hAC_disj hxA (heq ▸ M.subset_cl _ (by simp))
  have hBC_flat : ∀ y ∈ B, ∀ z ∈ C \ P₂, M.IsFlat ({y, z} : Finset α) ∧ M.rk ({y, z} : Finset α) = 2 := by
    intro y hyB z hz
    have hzC := (Finset.mem_sdiff.mp hz).1; have hzP2 := (Finset.mem_sdiff.mp hz).2
    have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hBC_disj hyB (h ▸ hzC)
    have hrk2 := M.rk_pair_of_isSimple hS hyz
    refine ⟨fun w hw => ?_, hrk2⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {y, z} := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {y, z}); omega
    have hwH1 : w ∈ H₁ := M.cl_subset_of_isFlat hH₁
      (Finset.insert_subset (hB_sub_H1 hyB) (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hzC).1)) hw_cl
    have hwy : w ≠ y := fun h => hw (by simp [h])
    have hwz : w ≠ z := fun h => hw (by simp [h])
    rw [hH1_eq] at hwH1
    rcases Finset.mem_union.mp hwH1 with hwB | hwC
    · have hL2eq := (M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk (M.subset_cl B hyB) (M.subset_cl B hwB)
      have hsub : L₂ ⊆ M.cl {y, z} := hL2eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL2_flat hsub (by rw [hL2_rk, M.rk_cl, hrk2])
      exact hzP2 (Finset.mem_inter.mpr ⟨heq ▸ M.subset_cl _ (by simp), hzC⟩)
    · have hCeq := (M.unique_line_of_ne hS hwz.symm).2.2 C hC_flat hCrk hzC hwC
      have hsub : C ⊆ M.cl {y, z} := hCeq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hC_flat hsub (by rw [hCrk, M.rk_cl, hrk2])
      exact Finset.disjoint_left.mp hBC_disj hyB (heq ▸ M.subset_cl _ (by simp))
  -- Exact classification of `L₂_set`.
  let E_AB := (A ×ˢ B).image (fun p => ({p.1, p.2} : Finset α))
  let E_AC := (A ×ˢ (C \ P₁)).image (fun p => ({p.1, p.2} : Finset α))
  let E_BC := (B ×ˢ (C \ P₂)).image (fun p => ({p.1, p.2} : Finset α))
  have hL2_eq_set : M.slice M.botFlat Finset.univ 2 =
      insert L₁ (insert L₂ (insert C (E_AB ∪ E_AC ∪ E_BC))) := by
    ext L
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
      true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_AC, E_BC]
    constructor
    · rintro ⟨hL, hrkL⟩
      by_cases h1 : 2 ≤ (L ∩ L₁).card
      · left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ L₁).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 L₁ hL1_flat hL1_rk hu1.2 hv1.2).symm
      by_cases h2 : 2 ≤ (L ∩ L₂).card
      · right; left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ L₂).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 L₂ hL2_flat hL2_rk hu1.2 hv1.2).symm
      by_cases h3 : 2 ≤ (L ∩ C).card
      · right; right; left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ C).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 C hC_flat hCrk hu1.2 hv1.2).symm
      right; right; right
      have hLcard2 : 2 ≤ L.card := hrkL ▸ M.rk_le_card L
      obtain ⟨u, huL, v, hvL, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hnot_in : ∀ (LX : Finset α), (L ∩ LX).card < 2 → ¬ (u ∈ LX ∧ v ∈ LX) := fun LX hlt ⟨huX, hvX⟩ => by
        have hsub : ({u, v} : Finset α) ⊆ L ∩ LX := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨huL, huX⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hvL, hvX⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; omega
      have hP1C : P₁ ⊆ C := Finset.inter_subset_right
      have hP2C : P₂ ⊆ C := Finset.inter_subset_right
      have hC0C : C₀ ⊆ C := Finset.sdiff_subset
      have hP1_in_CP2 : P₁ ⊆ C \ P₂ := fun z hz => Finset.mem_sdiff.mpr ⟨hP1C hz, fun h => Finset.disjoint_left.mp hP1P2_disj hz h⟩
      have hP2_in_CP1 : P₂ ⊆ C \ P₁ := fun z hz => Finset.mem_sdiff.mpr ⟨hP2C hz, fun h => Finset.disjoint_left.mp hP1P2_disj h hz⟩
      have hC0_in_CP1 : C₀ ⊆ C \ P₁ := fun z hz => Finset.mem_sdiff.mpr ⟨hC0C hz, fun h => Finset.disjoint_left.mp hC0P1 hz h⟩
      have hC0_in_CP2 : C₀ ⊆ C \ P₂ := fun z hz => Finset.mem_sdiff.mpr ⟨hC0C hz, fun h => Finset.disjoint_left.mp hC0P2 hz h⟩
      rcases h_univ u with huA | huB | huP1 | huP2 | huC0 <;>
        rcases h_univ v with hvA | hvB | hvP1 | hvP2 | hvC0
      · exact (hnot_in L₁ (by omega) ⟨M.subset_cl A huA, M.subset_cl A hvA⟩).elim
      · left; left; exact ⟨(u, v), ⟨huA, hvB⟩, M.eq_of_subset_of_rk_eq (hAB_flat u huA v hvB).1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hAB_flat u huA v hvB).2, hrkL])⟩
      · exact (hnot_in L₁ (by omega) ⟨M.subset_cl A huA, (Finset.mem_inter.mp hvP1).1⟩).elim
      · left; right; exact ⟨(u, v), ⟨huA, hP2_in_CP1 hvP2⟩, M.eq_of_subset_of_rk_eq (hAC_flat u huA v (hP2_in_CP1 hvP2)).1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hAC_flat u huA v (hP2_in_CP1 hvP2)).2, hrkL])⟩
      · left; right; exact ⟨(u, v), ⟨huA, hC0_in_CP1 hvC0⟩, M.eq_of_subset_of_rk_eq (hAC_flat u huA v (hC0_in_CP1 hvC0)).1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hAC_flat u huA v (hC0_in_CP1 hvC0)).2, hrkL])⟩
      · left; left; exact ⟨(v, u), ⟨hvA, huB⟩, M.eq_of_subset_of_rk_eq (hAB_flat v hvA u huB).1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [(hAB_flat v hvA u huB).2, hrkL])⟩
      · exact (hnot_in L₂ (by omega) ⟨M.subset_cl B huB, M.subset_cl B hvB⟩).elim
      · right; exact ⟨(u, v), ⟨huB, hP1_in_CP2 hvP1⟩, M.eq_of_subset_of_rk_eq (hBC_flat u huB v (hP1_in_CP2 hvP1)).1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hBC_flat u huB v (hP1_in_CP2 hvP1)).2, hrkL])⟩
      · exact (hnot_in L₂ (by omega) ⟨M.subset_cl B huB, (Finset.mem_inter.mp hvP2).1⟩).elim
      · right; exact ⟨(u, v), ⟨huB, hC0_in_CP2 hvC0⟩, M.eq_of_subset_of_rk_eq (hBC_flat u huB v (hC0_in_CP2 hvC0)).1 (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hBC_flat u huB v (hC0_in_CP2 hvC0)).2, hrkL])⟩
      · exact (hnot_in L₁ (by omega) ⟨(Finset.mem_inter.mp huP1).1, M.subset_cl A hvA⟩).elim
      · right; exact ⟨(v, u), ⟨hvB, hP1_in_CP2 huP1⟩, M.eq_of_subset_of_rk_eq (hBC_flat v hvB u (hP1_in_CP2 huP1)).1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [(hBC_flat v hvB u (hP1_in_CP2 huP1)).2, hrkL])⟩
      · exact (hnot_in C (by omega) ⟨hP1C huP1, hP1C hvP1⟩).elim
      · exact (hnot_in C (by omega) ⟨hP1C huP1, hP2C hvP2⟩).elim
      · exact (hnot_in C (by omega) ⟨hP1C huP1, hC0C hvC0⟩).elim
      · left; right; exact ⟨(v, u), ⟨hvA, hP2_in_CP1 huP2⟩, M.eq_of_subset_of_rk_eq (hAC_flat v hvA u (hP2_in_CP1 huP2)).1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [(hAC_flat v hvA u (hP2_in_CP1 huP2)).2, hrkL])⟩
      · exact (hnot_in L₂ (by omega) ⟨(Finset.mem_inter.mp huP2).1, M.subset_cl B hvB⟩).elim
      · exact (hnot_in C (by omega) ⟨hP2C huP2, hP1C hvP1⟩).elim
      · exact (hnot_in C (by omega) ⟨hP2C huP2, hP2C hvP2⟩).elim
      · exact (hnot_in C (by omega) ⟨hP2C huP2, hC0C hvC0⟩).elim
      · left; right; exact ⟨(v, u), ⟨hvA, hC0_in_CP1 huC0⟩, M.eq_of_subset_of_rk_eq (hAC_flat v hvA u (hC0_in_CP1 huC0)).1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [(hAC_flat v hvA u (hC0_in_CP1 huC0)).2, hrkL])⟩
      · right; exact ⟨(v, u), ⟨hvB, hC0_in_CP2 huC0⟩, M.eq_of_subset_of_rk_eq (hBC_flat v hvB u (hC0_in_CP2 huC0)).1 (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [(hBC_flat v hvB u (hC0_in_CP2 huC0)).2, hrkL])⟩
      · exact (hnot_in C (by omega) ⟨hC0C huC0, hP1C hvP1⟩).elim
      · exact (hnot_in C (by omega) ⟨hC0C huC0, hP2C hvP2⟩).elim
      · exact (hnot_in C (by omega) ⟨hC0C huC0, hC0C hvC0⟩).elim
    · rintro (rfl | rfl | rfl | ((⟨⟨x, y⟩, ⟨hxA, hyB⟩, rfl⟩ | ⟨⟨x, z⟩, ⟨hxA, hz⟩, rfl⟩) | ⟨⟨y, z⟩, ⟨hyB, hz⟩, rfl⟩))
      · exact ⟨hL1_flat, hL1_rk⟩
      · exact ⟨hL2_flat, hL2_rk⟩
      · exact ⟨hC_flat, hCrk⟩
      · exact hAB_flat x hxA y hyB
      · exact hAC_flat x hxA z hz
      · exact hBC_flat y hyB z hz
  -- Hyperplanes of M in A2!
  have hH1y_flat : ∀ y ∈ B, M.IsFlat (insert y L₁) ∧ M.rk (insert y L₁) = 3 := by
    intro y hyB
    have hyL1 : y ∉ L₁ := fun h => (Finset.mem_compl.mp hyB) (hL1_sub_H2 h)
    have hrk3 : M.rk (insert y L₁) = 3 := by
      have h1 := hL1_flat y hyL1; have h2 := M.rk_insert_le_add_one L₁ y; omega
    refine ⟨fun w hw => ?_, hrk3⟩
    by_contra hle
    have hw_cl : w ∈ M.cl (insert y L₁) := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w (insert y L₁)); omega
    have hcl_rk : M.rk (M.cl (insert y L₁)) = 3 := by rw [M.rk_cl, hrk3]
    have hwy : w ≠ y := fun h => hw (by simp [h])
    have hwL1 : w ∉ L₁ := fun h => hw (Finset.mem_insert_of_mem h)
    rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
    · exact hwL1 (M.subset_cl A hwA)
    · have hL2eq := (M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk (M.subset_cl B hyB) (M.subset_cl B hwB)
      have hL2sub : L₂ ⊆ M.cl (insert y L₁) := hL2eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self _ _)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hABsub : A ∪ B ⊆ M.cl (insert y L₁) := Finset.union_subset
        ((M.subset_cl A).trans ((Finset.subset_insert y L₁).trans (M.subset_cl _))) ((M.subset_cl B).trans hL2sub)
      have := M.rk_mono hABsub; omega
    · exact hwL1 (Finset.mem_inter.mp hwP1).1
    · have hwH2 : w ∈ H₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hwP2).2).2
      have hsub2 : M.cl (insert w L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂ (Finset.insert_subset hwH2 hL1_sub_H2)
      have heq2 : M.cl (insert w L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
        (by rw [M.rk_cl_insert_eq_succ hL1_flat hwL1, hL1_rk, hH₂_rk])
      have h2sub : H₂ ⊆ M.cl (insert y L₁) := heq2 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset hw_cl ((Finset.subset_insert y L₁).trans (M.subset_cl _)))
      have heq : H₂ = M.cl (insert y L₁) := M.eq_of_subset_of_rk_eq hH₂ h2sub (by omega)
      exact (Finset.mem_compl.mp hyB) (heq ▸ M.subset_cl _ (Finset.mem_insert_self _ _))
    · have hwH2 : w ∈ H₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwC0).1).2
      have hsub2 : M.cl (insert w L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂ (Finset.insert_subset hwH2 hL1_sub_H2)
      have heq2 : M.cl (insert w L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
        (by rw [M.rk_cl_insert_eq_succ hL1_flat hwL1, hL1_rk, hH₂_rk])
      have h2sub : H₂ ⊆ M.cl (insert y L₁) := heq2 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset hw_cl ((Finset.subset_insert y L₁).trans (M.subset_cl _)))
      have heq : H₂ = M.cl (insert y L₁) := M.eq_of_subset_of_rk_eq hH₂ h2sub (by omega)
      exact (Finset.mem_compl.mp hyB) (heq ▸ M.subset_cl _ (Finset.mem_insert_self _ _))
  have hH2x_flat : ∀ x ∈ A, M.IsFlat (insert x L₂) ∧ M.rk (insert x L₂) = 3 := by
    intro x hxA
    have hxL2 : x ∉ L₂ := fun h => (Finset.mem_compl.mp hxA) (hL2_sub_H1 h)
    have hrk3 : M.rk (insert x L₂) = 3 := by
      have h1 := hL2_flat x hxL2; have h2 := M.rk_insert_le_add_one L₂ x; omega
    refine ⟨fun w hw => ?_, hrk3⟩
    by_contra hle
    have hw_cl : w ∈ M.cl (insert x L₂) := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w (insert x L₂)); omega
    have hcl_rk : M.rk (M.cl (insert x L₂)) = 3 := by rw [M.rk_cl, hrk3]
    have hwx : w ≠ x := fun h => hw (by simp [h])
    have hwL2 : w ∉ L₂ := fun h => hw (Finset.mem_insert_of_mem h)
    rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
    · have hL1eq := (M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk (M.subset_cl A hxA) (M.subset_cl A hwA)
      have hL1sub : L₁ ⊆ M.cl (insert x L₂) := hL1eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self _ _)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hABsub : A ∪ B ⊆ M.cl (insert x L₂) := Finset.union_subset
        ((M.subset_cl A).trans hL1sub) ((M.subset_cl B).trans ((Finset.subset_insert x L₂).trans (M.subset_cl _)))
      have := M.rk_mono hABsub; omega
    · exact hwL2 (M.subset_cl B hwB)
    · have hwH1 : w ∈ H₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hwP1).2).1
      have hsub1 : M.cl (insert w L₂) ⊆ H₁ := M.cl_subset_of_isFlat hH₁ (Finset.insert_subset hwH1 hL2_sub_H1)
      have heq1 : M.cl (insert w L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub1
        (by rw [M.rk_cl_insert_eq_succ hL2_flat hwL2, hL2_rk, hH₁_rk])
      have h1sub : H₁ ⊆ M.cl (insert x L₂) := heq1 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset hw_cl ((Finset.subset_insert x L₂).trans (M.subset_cl _)))
      have heq : H₁ = M.cl (insert x L₂) := M.eq_of_subset_of_rk_eq hH₁ h1sub (by omega)
      exact (Finset.mem_compl.mp hxA) (heq ▸ M.subset_cl _ (Finset.mem_insert_self _ _))
    · exact hwL2 (Finset.mem_inter.mp hwP2).1
    · have hwH1 : w ∈ H₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwC0).1).1
      have hsub1 : M.cl (insert w L₂) ⊆ H₁ := M.cl_subset_of_isFlat hH₁ (Finset.insert_subset hwH1 hL2_sub_H1)
      have heq1 : M.cl (insert w L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub1
        (by rw [M.rk_cl_insert_eq_succ hL2_flat hwL2, hL2_rk, hH₁_rk])
      have h1sub : H₁ ⊆ M.cl (insert x L₂) := heq1 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset hw_cl ((Finset.subset_insert x L₂).trans (M.subset_cl _)))
      have heq : H₁ = M.cl (insert x L₂) := M.eq_of_subset_of_rk_eq hH₁ h1sub (by omega)
      exact (Finset.mem_compl.mp hxA) (heq ▸ M.subset_cl _ (Finset.mem_insert_self _ _))
  have htriple_flat : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C₀,
      M.IsFlat ({x, y, z} : Finset α) ∧ M.rk ({x, y, z} : Finset α) = 3 := by
    intro x hxA y hyB z hzC0
    have hxy := hAB_flat x hxA y hyB
    have hz_not : z ∉ ({x, y} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
      · exact Finset.disjoint_left.mp hAC0 hxA hzC0
      · exact Finset.disjoint_left.mp hBC0 hyB hzC0
    have hrk3 : M.rk ({x, y, z} : Finset α) = 3 := by
      have hcomm : ({x, y, z} : Finset α) = insert z {x, y} := by ext w; simp; tauto
      rw [hcomm]; have h1 := hxy.1 z hz_not; have h2 := M.rk_insert_le_add_one {x, y} z; omega
    refine ⟨fun w hw => ?_, hrk3⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {x, y, z} := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {x, y, z}); omega
    have hcl_rk : M.rk (M.cl {x, y, z}) = 3 := by rw [M.rk_cl, hrk3]
    have hwx : w ≠ x := fun h => hw (by simp [h])
    have hwy : w ≠ y := fun h => hw (by simp [h])
    have hwz : w ≠ z := fun h => hw (by simp [h])
    have hzC : z ∈ C := (Finset.mem_sdiff.mp hzC0).1
    have hz_notL1 : z ∉ L₁ := fun h => Finset.disjoint_left.mp hC0P1 hzC0 (Finset.mem_inter.mpr ⟨h, hzC⟩)
    have hz_notL2 : z ∉ L₂ := fun h => Finset.disjoint_left.mp hC0P2 hzC0 (Finset.mem_inter.mpr ⟨h, hzC⟩)
    rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
    · have hL1sub : L₁ ⊆ M.cl {x, y, z} :=
        (M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk (M.subset_cl A hxA) (M.subset_cl A hwA) ▸
          M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hsub2 : M.cl (insert z L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂ (Finset.insert_subset (Finset.mem_inter.mp hzC).2 hL1_sub_H2)
      have heq2 : M.cl (insert z L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
        (by rw [M.rk_cl_insert_eq_succ hL1_flat hz_notL1, hL1_rk, hH₂_rk])
      have h2sub : H₂ ⊆ M.cl {x, y, z} := heq2 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) hL1sub)
      exact (Finset.mem_compl.mp hyB) ((M.eq_of_subset_of_rk_eq hH₂ h2sub (by omega)) ▸ M.subset_cl _ (by simp))
    · have hL2sub : L₂ ⊆ M.cl {x, y, z} :=
        (M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk (M.subset_cl B hyB) (M.subset_cl B hwB) ▸
          M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hsub1 : M.cl (insert z L₂) ⊆ H₁ := M.cl_subset_of_isFlat hH₁ (Finset.insert_subset (Finset.mem_inter.mp hzC).1 hL2_sub_H1)
      have heq1 : M.cl (insert z L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub1
        (by rw [M.rk_cl_insert_eq_succ hL2_flat hz_notL2, hL2_rk, hH₁_rk])
      have h1sub : H₁ ⊆ M.cl {x, y, z} := heq1 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) hL2sub)
      exact (Finset.mem_compl.mp hxA) ((M.eq_of_subset_of_rk_eq hH₁ h1sub (by omega)) ▸ M.subset_cl _ (by simp))
    · have hL1sub : L₁ ⊆ M.cl {x, y, z} :=
        (M.unique_line_of_ne hS hwx.symm).2.2 L₁ hL1_flat hL1_rk (M.subset_cl A hxA) (Finset.mem_inter.mp hwP1).1 ▸
          M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hsub2 : M.cl (insert z L₁) ⊆ H₂ := M.cl_subset_of_isFlat hH₂ (Finset.insert_subset (Finset.mem_inter.mp hzC).2 hL1_sub_H2)
      have heq2 : M.cl (insert z L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
        (by rw [M.rk_cl_insert_eq_succ hL1_flat hz_notL1, hL1_rk, hH₂_rk])
      have h2sub : H₂ ⊆ M.cl {x, y, z} := heq2 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) hL1sub)
      exact (Finset.mem_compl.mp hyB) ((M.eq_of_subset_of_rk_eq hH₂ h2sub (by omega)) ▸ M.subset_cl _ (by simp))
    · have hL2sub : L₂ ⊆ M.cl {x, y, z} :=
        (M.unique_line_of_ne hS hwy.symm).2.2 L₂ hL2_flat hL2_rk (M.subset_cl B hyB) (Finset.mem_inter.mp hwP2).1 ▸
          M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hsub1 : M.cl (insert z L₂) ⊆ H₁ := M.cl_subset_of_isFlat hH₁ (Finset.insert_subset (Finset.mem_inter.mp hzC).1 hL2_sub_H1)
      have heq1 : M.cl (insert z L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub1
        (by rw [M.rk_cl_insert_eq_succ hL2_flat hz_notL2, hL2_rk, hH₁_rk])
      have h1sub : H₁ ⊆ M.cl {x, y, z} := heq1 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) hL2sub)
      exact (Finset.mem_compl.mp hxA) ((M.eq_of_subset_of_rk_eq hH₁ h1sub (by omega)) ▸ M.subset_cl _ (by simp))
    · have hCsub : C ⊆ M.cl {x, y, z} :=
        (M.unique_line_of_ne hS hwz.symm).2.2 C hC_flat hCrk hzC (Finset.mem_sdiff.mp hwC0).1 ▸
          M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have hx_notC : x ∉ C := fun h => Finset.disjoint_left.mp hAC_disj hxA h
      have hsub2 : M.cl (insert x C) ⊆ H₂ := M.cl_subset_of_isFlat hH₂ (Finset.insert_subset (hA_sub_H2 hxA) Finset.inter_subset_right)
      have heq2 : M.cl (insert x C) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub2
        (by rw [M.rk_cl_insert_eq_succ hC_flat hx_notC, hCrk, hH₂_rk])
      have h2sub : H₂ ⊆ M.cl {x, y, z} := heq2 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) hCsub)
      exact (Finset.mem_compl.mp hyB) ((M.eq_of_subset_of_rk_eq hH₂ h2sub (by omega)) ▸ M.subset_cl _ (by simp))
  let F_1B := B.image (fun y => insert y L₁)
  let F_2A := A.image (fun x => insert x L₂)
  let T_ABC := ((A ×ˢ B) ×ˢ C₀).image (fun t => ({t.1.1, t.1.2, t.2} : Finset α))
  have hL3_eq_set : M.slice M.botFlat Finset.univ 3 =
      insert H₁ (insert H₂ (F_1B ∪ F_2A ∪ T_ABC)) := by
    ext H
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
      true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product, F_1B, F_2A, T_ABC]
    constructor
    · rintro ⟨hH, hrkH⟩
      by_cases hH1 : H = H₁; · exact Or.inl hH1
      by_cases hH2 : H = H₂; · exact Or.inr (Or.inl hH2)
      right; right
      by_cases hL1H : L₁ ⊆ H
      · left; left
        have hne : L₁ ≠ H := fun h => by rw [← h] at hrkH; omega
        obtain ⟨w, hwH, hwL1⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hL1H h))
        rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
        · exact (hwL1 (M.subset_cl A hwA)).elim
        · exact ⟨w, hwB, M.eq_of_subset_of_rk_eq (hH1y_flat w hwB).1 (Finset.insert_subset hwH hL1H) (by rw [(hH1y_flat w hwB).2, hrkH])⟩
        · exact (hwL1 (Finset.mem_inter.mp hwP1).1).elim
        · exfalso
          have hwH2 : w ∈ H₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hwP2).2).2
          have heq2 : M.cl (insert w L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH₂ (Finset.insert_subset hwH2 hL1_sub_H2))
            (by rw [M.rk_cl_insert_eq_succ hL1_flat hwL1, hL1_rk, hH₂_rk])
          exact hH2 (M.eq_of_subset_of_rk_eq hH₂ (heq2 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hL1H)) (by omega)).symm
        · exfalso
          have hwH2 : w ∈ H₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwC0).1).2
          have heq2 : M.cl (insert w L₁) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH₂ (Finset.insert_subset hwH2 hL1_sub_H2))
            (by rw [M.rk_cl_insert_eq_succ hL1_flat hwL1, hL1_rk, hH₂_rk])
          exact hH2 (M.eq_of_subset_of_rk_eq hH₂ (heq2 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hL1H)) (by omega)).symm
      by_cases hL2H : L₂ ⊆ H
      · left; right
        have hne : L₂ ≠ H := fun h => by rw [← h] at hrkH; omega
        obtain ⟨w, hwH, hwL2⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hL2H h))
        rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
        · exact ⟨w, hwA, M.eq_of_subset_of_rk_eq (hH2x_flat w hwA).1 (Finset.insert_subset hwH hL2H) (by rw [(hH2x_flat w hwA).2, hrkH])⟩
        · exact (hwL2 (M.subset_cl B hwB)).elim
        · exfalso
          have hwH1 : w ∈ H₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hwP1).2).1
          have heq1 : M.cl (insert w L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH₁ (Finset.insert_subset hwH1 hL2_sub_H1))
            (by rw [M.rk_cl_insert_eq_succ hL2_flat hwL2, hL2_rk, hH₁_rk])
          exact hH1 (M.eq_of_subset_of_rk_eq hH₁ (heq1 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hL2H)) (by omega)).symm
        · exact (hwL2 (Finset.mem_inter.mp hwP2).1).elim
        · exfalso
          have hwH1 : w ∈ H₁ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwC0).1).1
          have heq1 : M.cl (insert w L₂) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH₁ (Finset.insert_subset hwH1 hL2_sub_H1))
            (by rw [M.rk_cl_insert_eq_succ hL2_flat hwL2, hL2_rk, hH₁_rk])
          exact hH1 (M.eq_of_subset_of_rk_eq hH₁ (heq1 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hL2H)) (by omega)).symm
      right
      have hnotC : ¬ (C ⊆ H) := fun hCH => by
        have hne : C ≠ H := fun h => by rw [← h] at hrkH; omega
        obtain ⟨w, hwH, hwC⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hCH h))
        rcases h_univ w with hwA | hwB | hwP1 | hwP2 | hwC0
        · have heq2 : M.cl (insert w C) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH₂ (Finset.insert_subset (hA_sub_H2 hwA) Finset.inter_subset_right))
            (by rw [M.rk_cl_insert_eq_succ hC_flat hwC, hCrk, hH₂_rk])
          exact hH2 (M.eq_of_subset_of_rk_eq hH₂ (heq2 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hCH)) (by omega)).symm
        · have heq1 : M.cl (insert w C) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH₁ (Finset.insert_subset (hB_sub_H1 hwB) Finset.inter_subset_left))
            (by rw [M.rk_cl_insert_eq_succ hC_flat hwC, hCrk, hH₁_rk])
          exact hH1 (M.eq_of_subset_of_rk_eq hH₁ (heq1 ▸ M.cl_subset_of_isFlat hH (Finset.insert_subset hwH hCH)) (by omega)).symm
        · exact hwC (Finset.mem_inter.mp hwP1).2
        · exact hwC (Finset.mem_inter.mp hwP2).2
        · exact hwC (Finset.mem_sdiff.mp hwC0).1
      have hcap_le1 : ∀ LX : Finset α, M.IsFlat LX → M.rk LX = 2 → ¬ (LX ⊆ H) → (H ∩ LX).card ≤ 1 := by
        intro LX hLX hrLX hnot
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H ∩ LX).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        exact hnot ((M.unique_line_of_ne hS huv).2.2 LX hLX hrLX hu1.2 hv1.2 ▸
          M.cl_subset_of_isFlat hH (Finset.insert_subset hu1.1 (Finset.singleton_subset_iff.mpr hv1.1)))
      have hcL1 := hcap_le1 L₁ hL1_flat hL1_rk hL1H
      have hcL2 := hcap_le1 L₂ hL2_flat hL2_rk hL2H
      have hcC := hcap_le1 C hC_flat hCrk hnotC
      have hHcard3 : 3 ≤ H.card := hrkH ▸ M.rk_le_card H
      have hHP1 : Disjoint H P₁ := Finset.disjoint_left.mpr fun p hpH hpP1 => by
        have hsub : H.erase p ⊆ B := fun u hu => by
          have hup := (Finset.mem_erase.mp hu).1; have huH := (Finset.mem_erase.mp hu).2
          rcases h_univ u with huA | huB | huP1 | huP2 | huC0
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ L₁ := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP1).1⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, M.subset_cl A huA⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
          · exact huB
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ C := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP1).2⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, (Finset.mem_inter.mp huP1).2⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ C := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP1).2⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, (Finset.mem_inter.mp huP2).2⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ C := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP1).2⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, (Finset.mem_sdiff.mp huC0).1⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
        have hsub2 : H.erase p ⊆ H ∩ L₂ := Finset.subset_inter (Finset.erase_subset p H) (hsub.trans (M.subset_cl B))
        have := Finset.card_le_card hsub2; rw [Finset.card_erase_of_mem hpH] at this; omega
      have hHP2 : Disjoint H P₂ := Finset.disjoint_left.mpr fun p hpH hpP2 => by
        have hsub : H.erase p ⊆ A := fun u hu => by
          have hup := (Finset.mem_erase.mp hu).1; have huH := (Finset.mem_erase.mp hu).2
          rcases h_univ u with huA | huB | huP1 | huP2 | huC0
          · exact huA
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ L₂ := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP2).1⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, M.subset_cl B huB⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ C := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP2).2⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, (Finset.mem_inter.mp huP1).2⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ C := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP2).2⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, (Finset.mem_inter.mp huP2).2⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
          · exfalso
            have h2 : ({p, u} : Finset α) ⊆ H ∩ C := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_inter.mpr ⟨hpH, (Finset.mem_inter.mp hpP2).2⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨huH, (Finset.mem_sdiff.mp huC0).1⟩
            have := Finset.card_le_card h2; rw [Finset.card_pair hup.symm] at this; omega
        have hsub2 : H.erase p ⊆ H ∩ L₁ := Finset.subset_inter (Finset.erase_subset p H) (hsub.trans (M.subset_cl A))
        have := Finset.card_le_card hsub2; rw [Finset.card_erase_of_mem hpH] at this; omega
      have hH_part : H = (H ∩ A) ∪ (H ∩ B) ∪ (H ∩ C₀) := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro huH
          rcases h_univ u with huA | huB | huP1 | huP2 | huC0
          · exact Or.inl (Or.inl ⟨huH, huA⟩)
          · exact Or.inl (Or.inr ⟨huH, huB⟩)
          · exact (Finset.disjoint_left.mp hHP1 huH huP1).elim
          · exact (Finset.disjoint_left.mp hHP2 huH huP2).elim
          · exact Or.inr ⟨huH, huC0⟩
        · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
      have hcA : (H ∩ A).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (M.subset_cl A))) hcL1
      have hcB : (H ∩ B).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (M.subset_cl B))) hcL2
      have hcC0 : (H ∩ C₀).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)) hcC
      have hsum3 : H.card ≤ (H ∩ A).card + (H ∩ B).card + (H ∩ C₀).card := by
        calc H.card = ((H ∩ A) ∪ (H ∩ B) ∪ (H ∩ C₀)).card := by rw [← hH_part]
          _ ≤ ((H ∩ A) ∪ (H ∩ B)).card + (H ∩ C₀).card := Finset.card_union_le _ _
          _ ≤ (H ∩ A).card + (H ∩ B).card + (H ∩ C₀).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (H ∩ A).card = 1)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (H ∩ B).card = 1)
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : (H ∩ C₀).card = 1)
      have hx1 := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
      have hy1 := Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)
      have hz1 := Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)
      refine ⟨((x, y), z), ⟨⟨hx1.2, hy1.2⟩, hz1.2⟩, ?_⟩
      dsimp only
      have hf := htriple_flat x hx1.2 y hy1.2 z hz1.2
      exact M.eq_of_subset_of_rk_eq hf.1
        (Finset.insert_subset hx1.1 (Finset.insert_subset hy1.1 (Finset.singleton_subset_iff.mpr hz1.1))) (by rw [hf.2, hrkH])
    · rintro (rfl | rfl | ((⟨y, hyB, rfl⟩ | ⟨x, hxA, rfl⟩) | ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hxA, hyB⟩, hzC0⟩, rfl⟩))
      · exact ⟨hH₁, hH₁_rk⟩
      · exact ⟨hH₂, hH₂_rk⟩
      · exact hH1y_flat y hyB
      · exact hH2x_flat x hxA
      · exact htriple_flat x hxA y hyB z hzC0
  -- Evaluate exact counts & sums in A2!
  set a : ℕ := A.card
  set b : ℕ := B.card
  set c₀ : ℕ := C₀.card
  set ε₁ : ℕ := P₁.card
  set ε₂ : ℕ := P₂.card
  have ha2 : 2 ≤ a := hArk ▸ M.rk_le_card A
  have hb2 : 2 ≤ b := hBrk ▸ M.rk_le_card B
  have hL1_card : L₁.card = a + ε₁ := by rw [hL1_eq, Finset.card_union_of_disjoint hAP1]
  have hL2_card : L₂.card = b + ε₂ := by rw [hL2_eq, Finset.card_union_of_disjoint hBP2]
  have hC_card : C.card = c₀ + ε₁ + ε₂ := by
    rw [hC_part, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hC0P2, hP1P2_disj⟩),
      Finset.card_union_of_disjoint hC0P1]
  have hCP1_eq : C \ P₁ = C₀ ∪ P₂ := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hzC, hzP1⟩
      rw [hC_part] at hzC
      rcases Finset.mem_union.mp hzC with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · exact (hzP1 h).elim
      · exact Or.inr h
    · rintro (hz | hz)
      · exact ⟨(Finset.mem_sdiff.mp hz).1, fun h => Finset.disjoint_left.mp hC0P1 hz h⟩
      · exact ⟨(Finset.mem_inter.mp hz).2, fun h => Finset.disjoint_left.mp hP1P2_disj h hz⟩
  have hCP2_eq : C \ P₂ = C₀ ∪ P₁ := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hzC, hzP2⟩
      rw [hC_part] at hzC
      rcases Finset.mem_union.mp hzC with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact (hzP2 h).elim
    · rintro (hz | hz)
      · exact ⟨(Finset.mem_sdiff.mp hz).1, fun h => Finset.disjoint_left.mp hC0P2 hz h⟩
      · exact ⟨(Finset.mem_inter.mp hz).2, fun h => Finset.disjoint_left.mp hP1P2_disj hz h⟩
  have hCP1_card : (C \ P₁).card = c₀ + ε₂ := by rw [hCP1_eq, Finset.card_union_of_disjoint hC0P2]
  have hCP2_card : (C \ P₂).card = c₀ + ε₁ := by rw [hCP2_eq, Finset.card_union_of_disjoint hC0P1]
  have hH1_card : H₁.card = b + c₀ + ε₁ + ε₂ := by rw [hH1_eq, Finset.card_union_of_disjoint hBC_disj, hC_card]; omega
  have hH2_card : H₂.card = a + c₀ + ε₁ + ε₂ := by rw [hH2_eq, Finset.card_union_of_disjoint hAC_disj, hC_card]; omega
  -- Disjointness & injectivity for lines in A2.
  have hACP1_disj : Disjoint A (C \ P₁) := Disjoint.mono_right Finset.sdiff_subset hAC_disj
  have hBCP2_disj : Disjoint B (C \ P₂) := Disjoint.mono_right Finset.sdiff_subset hBC_disj
  have hinj_pair : ∀ (X Y : Finset α), Disjoint X Y →
      Set.InjOn (fun p : α × α => ({p.1, p.2} : Finset α)) ((X ×ˢ Y : Finset (α × α)) : Set (α × α)) := by
    intro X Y hd ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    dsimp only at heq
    have h1 := Finset.mem_product.mp hp₁; have h2 := Finset.mem_product.mp hp₂
    have hx1 : x₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
    have hy1 : y₁ ∈ ({x₂, y₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ex : x₁ = x₂ := by
      rcases Finset.mem_insert.mp hx1 with rfl | h
      · rfl
      · exact (Finset.disjoint_left.mp hd h1.1 (Finset.mem_singleton.mp h ▸ h2.2)).elim
    have ey : y₁ = y₂ := by
      rcases Finset.mem_insert.mp hy1 with h | h
      · exact (Finset.disjoint_left.mp hd (h ▸ h2.1) h1.2).elim
      · exact Finset.mem_singleton.mp h
    exact Prod.ext ex ey
  have hsum_pair_gen : ∀ (X Y : Finset α), Disjoint X Y →
      ∑ L ∈ (X ×ˢ Y).image (fun p => ({p.1, p.2} : Finset α)), ((L.card : ℤ) - 1) =
        (X.card : ℤ) * (Y.card : ℤ) := by
    intro X Y hd
    rw [Finset.sum_image (hinj_pair X Y hd)]
    calc ∑ p ∈ X ×ˢ Y, ((({p.1, p.2} : Finset α).card : ℤ) - 1)
          = ∑ _p ∈ X ×ˢ Y, (1 : ℤ) := Finset.sum_congr rfl fun ⟨x, y⟩ hp => by
            have hne : x ≠ y := fun h => Finset.disjoint_left.mp hd (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)
            rw [Finset.card_pair hne]; norm_num
      _ = (X.card : ℤ) * (Y.card : ℤ) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have hd_AB_AC : Disjoint E_AB E_AC := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨x', z⟩, hp2, heq⟩
    have hy : y ∈ ({x', z} : Finset α) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_product.mp hp2).1 (Finset.mem_product.mp hp1).2
    · exact Finset.disjoint_left.mp hBC_disj (Finset.mem_product.mp hp1).2 (Finset.mem_sdiff.mp (Finset.mem_singleton.mp h ▸ (Finset.mem_product.mp hp2).2)).1
  have hd_AB_BC : Disjoint E_AB E_BC := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨y', z⟩, hp2, heq⟩
    have hx : x ∈ ({y', z} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
    · exact Finset.disjoint_left.mp hAC_disj (Finset.mem_product.mp hp1).1 (Finset.mem_sdiff.mp (Finset.mem_singleton.mp h ▸ (Finset.mem_product.mp hp2).2)).1
  have hd_AC_BC : Disjoint E_AC E_BC := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨x, z⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨y, z'⟩, hp2, heq⟩
    have hx : x ∈ ({y, z'} : Finset α) := heq.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
    · exact Finset.disjoint_left.mp hAC_disj (Finset.mem_product.mp hp1).1 (Finset.mem_sdiff.mp (Finset.mem_singleton.mp h ▸ (Finset.mem_product.mp hp2).2)).1
  have hL1_not_E : L₁ ∉ E_AB ∪ E_AC ∪ E_BC := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_AC, E_BC]
    rintro ((⟨⟨x, y⟩, ⟨_, hyB⟩, heq⟩ | ⟨⟨x, z⟩, ⟨_, hz⟩, heq⟩) | ⟨⟨y, z⟩, ⟨hyB, _⟩, heq⟩)
    · exact (Finset.mem_compl.mp hyB) (hL1_sub_H2 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mpr ⟨heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (Finset.mem_sdiff.mp hz).1⟩)
    · exact (Finset.mem_compl.mp hyB) (hL1_sub_H2 (heq ▸ Finset.mem_insert_self _ _))
  have hL2_not_E : L₂ ∉ E_AB ∪ E_AC ∪ E_BC := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_AC, E_BC]
    rintro ((⟨⟨x, y⟩, ⟨hxA, _⟩, heq⟩ | ⟨⟨x, z⟩, ⟨hxA, _⟩, heq⟩) | ⟨⟨y, z⟩, ⟨_, hz⟩, heq⟩)
    · exact (Finset.mem_compl.mp hxA) (hL2_sub_H1 (heq ▸ Finset.mem_insert_self _ _))
    · exact (Finset.mem_compl.mp hxA) (hL2_sub_H1 (heq ▸ Finset.mem_insert_self _ _))
    · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mpr ⟨heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (Finset.mem_sdiff.mp hz).1⟩)
  have hC_not_E : C ∉ E_AB ∪ E_AC ∪ E_BC := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, E_AB, E_AC, E_BC]
    rintro ((⟨⟨x, y⟩, ⟨hxA, _⟩, heq⟩ | ⟨⟨x, z⟩, ⟨hxA, _⟩, heq⟩) | ⟨⟨y, z⟩, ⟨hyB, _⟩, heq⟩)
    · exact Finset.disjoint_left.mp hAC_disj hxA (heq ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hAC_disj hxA (heq ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp hBC_disj hyB (heq ▸ Finset.mem_insert_self _ _)
  have hL1_ne_L2 : L₁ ≠ L₂ := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    exact Finset.disjoint_left.mp hL1L2_disj (M.subset_cl A hx) (h ▸ M.subset_cl A hx)
  have hL1_ne_C : L₁ ≠ C := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    exact Finset.disjoint_left.mp hAC_disj hx (h ▸ M.subset_cl A hx)
  have hL2_ne_C : L₂ ≠ C := fun h => by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < b)
    exact Finset.disjoint_left.mp hBC_disj hy (h ▸ M.subset_cl B hy)
  -- Disjointness & injectivity for hyperplanes in A2.
  have hF1B_inj : Set.InjOn (fun y => insert y L₁) (B : Set α) := fun y₁ hy₁ y₂ hy₂ heq => by
    dsimp only at heq
    have : y₁ ∈ insert y₂ L₁ := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp this with rfl | h
    · rfl
    · exact ((Finset.mem_compl.mp hy₁) (hL1_sub_H2 h)).elim
  have hF2A_inj : Set.InjOn (fun x => insert x L₂) (A : Set α) := fun x₁ hx₁ x₂ hx₂ heq => by
    dsimp only at heq
    have : x₁ ∈ insert x₂ L₂ := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp this with rfl | h
    · rfl
    · exact ((Finset.mem_compl.mp hx₁) (hL2_sub_H1 h)).elim
  have hT_inj : Set.InjOn (fun t : (α × α) × α => ({t.1.1, t.1.2, t.2} : Finset α))
      ((((A ×ˢ B) ×ˢ C₀) : Finset ((α × α) × α)) : Set ((α × α) × α)) := by
    rintro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
    dsimp only at heq
    have h1' := Finset.mem_product.mp h1; have h1'' := Finset.mem_product.mp h1'.1
    have h2' := Finset.mem_product.mp h2; have h2'' := Finset.mem_product.mp h2'.1
    have hx : x₁ = x₂ := by
      have hm : x₁ ∈ ({x₂, y₂, z₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp hAB_disj h1''.1 h2''.2).elim
      · exact (Finset.disjoint_left.mp hAC0 h1''.1 h2'.2).elim
    have hy : y₁ = y₂ := by
      have hm : y₁ ∈ ({x₂, y₂, z₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp hAB_disj h2''.1 h1''.2).elim
      · rfl
      · exact (Finset.disjoint_left.mp hBC0 h1''.2 h2'.2).elim
    have hz : z₁ = z₂ := by
      have hm : z₁ ∈ ({x₂, y₂, z₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (Finset.disjoint_left.mp hAC0 h2''.1 h1'.2).elim
      · exact (Finset.disjoint_left.mp hBC0 h2''.2 h1'.2).elim
      · rfl
    exact Prod.ext (Prod.ext hx hy) hz
  have hd_F1B_F2A : Disjoint F_1B F_2A := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x, hxA, heq⟩
    have hsub : A ⊆ insert x L₂ := (M.subset_cl A).trans ((Finset.subset_insert y L₁).trans (by rw [heq]))
    obtain ⟨u, huA, hux⟩ := Finset.exists_mem_ne (by omega : 1 < a) x
    rcases Finset.mem_insert.mp (hsub huA) with rfl | h
    · exact hux rfl
    · exact (Finset.mem_compl.mp huA) (hL2_sub_H1 h)
  have hd_F1B_T : Disjoint F_1B T_ABC := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨⟨x, y'⟩, z⟩, ht, heq⟩
    dsimp only at heq
    have h1p := Finset.mem_product.mp ht; have h2p := Finset.mem_product.mp h1p.1
    have hsub : A ⊆ ({x, y', z} : Finset α) := (M.subset_cl A).trans ((Finset.subset_insert y L₁).trans (by rw [heq]))
    obtain ⟨u, huA, hux⟩ := Finset.exists_mem_ne (by omega : 1 < a) x
    have hm := hsub huA; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hux rfl
    · exact Finset.disjoint_left.mp hAB_disj huA h2p.2
    · exact Finset.disjoint_left.mp hAC0 huA h1p.2
  have hd_F2A_T : Disjoint F_2A T_ABC := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨⟨x', y⟩, z⟩, ht, heq⟩
    dsimp only at heq
    have h1p := Finset.mem_product.mp ht; have h2p := Finset.mem_product.mp h1p.1
    have hsub : B ⊆ ({x', y, z} : Finset α) := (M.subset_cl B).trans ((Finset.subset_insert x L₂).trans (by rw [heq]))
    obtain ⟨u, huB, huy⟩ := Finset.exists_mem_ne (by omega : 1 < b) y
    have hm := hsub huB; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hAB_disj h2p.1 huB
    · exact huy rfl
    · exact Finset.disjoint_left.mp hBC0 huB h1p.2
  have hH1_ne_H2 : H₁ ≠ H₂ := fun h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < a)
    exact (Finset.mem_compl.mp hx) (h ▸ hA_sub_H2 hx)
  have hH1_not_rest : H₁ ∉ F_1B ∪ F_2A ∪ T_ABC := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, F_1B, F_2A, T_ABC]
    rintro ((⟨y, _, heq⟩ | ⟨x, hxA, heq⟩) | ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hxA, _⟩, _⟩, heq⟩)
    · obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < a)
      exact (Finset.mem_compl.mp hxA) (heq ▸ Finset.mem_insert_of_mem (M.subset_cl A hxA))
    · exact (Finset.mem_compl.mp hxA) (heq ▸ Finset.mem_insert_self _ _)
    · exact (Finset.mem_compl.mp hxA) (heq ▸ Finset.mem_insert_self _ _)
  have hH2_not_rest : H₂ ∉ F_1B ∪ F_2A ∪ T_ABC := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, F_1B, F_2A, T_ABC]
    rintro ((⟨y, hyB, heq⟩ | ⟨x, _, heq⟩) | ⟨⟨⟨x, y⟩, z⟩, ⟨⟨_, hyB⟩, _⟩, heq⟩)
    · exact (Finset.mem_compl.mp hyB) (heq ▸ Finset.mem_insert_self _ _)
    · obtain ⟨y, hyB⟩ := Finset.card_pos.mp (by omega : 0 < b)
      exact (Finset.mem_compl.mp hyB) (heq ▸ Finset.mem_insert_of_mem (M.subset_cl B hyB))
    · exact (Finset.mem_compl.mp hyB) (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hz1 : M.zPoly.coeff 1 = 2 + (a : ℤ) + (b : ℤ) + (a : ℤ) * (b : ℤ) * (c₀ : ℤ) := by
    rw [M.z1_eq_W3_of_isSimple hS hr, hL3_eq_set,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hH1_ne_H2, hH1_not_rest⟩),
      Finset.card_insert_of_notMem hH2_not_rest,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_F1B_T, hd_F2A_T⟩),
      Finset.card_union_of_disjoint hd_F1B_F2A,
      Finset.card_image_of_injOn hF1B_inj, Finset.card_image_of_injOn hF2A_inj,
      Finset.card_image_of_injOn hT_inj, Finset.card_product, Finset.card_product]
    push_cast; ring
  have hsumL : ∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1) =
      ((a : ℤ) + (ε₁ : ℤ) - 1) + ((b : ℤ) + (ε₂ : ℤ) - 1) + ((c₀ : ℤ) + (ε₁ : ℤ) + (ε₂ : ℤ) - 1) +
        (a : ℤ) * (b : ℤ) + (a : ℤ) * ((c₀ : ℤ) + (ε₂ : ℤ)) + (b : ℤ) * ((c₀ : ℤ) + (ε₁ : ℤ)) := by
    rw [hL2_eq_set,
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hL1_ne_L2, hL1_ne_C, hL1_not_E⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hL2_ne_C, hL2_not_E⟩),
      Finset.sum_insert hC_not_E,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_AB_BC, hd_AC_BC⟩),
      Finset.sum_union hd_AB_AC,
      hsum_pair_gen A B hAB_disj, hsum_pair_gen A (C \ P₁) hACP1_disj, hsum_pair_gen B (C \ P₂) hBCP2_disj,
      hL1_card, hL2_card, hC_card, hCP1_card, hCP2_card]
    push_cast; ring
  have hsumH : ∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ) =
      2 * (a : ℤ) * (b : ℤ) + 2 * (a : ℤ) + 2 * (b : ℤ) + 2 * (c₀ : ℤ) +
        2 * (ε₁ : ℤ) + 2 * (ε₂ : ℤ) + (b : ℤ) * (ε₁ : ℤ) + (a : ℤ) * (ε₂ : ℤ) +
        3 * (a : ℤ) * (b : ℤ) * (c₀ : ℤ) := by
    rw [hL3_eq_set,
      Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hH1_ne_H2, hH1_not_rest⟩),
      Finset.sum_insert hH2_not_rest,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_F1B_T, hd_F2A_T⟩),
      Finset.sum_union hd_F1B_F2A,
      Finset.sum_image hF1B_inj, Finset.sum_image hF2A_inj, Finset.sum_image hT_inj,
      hH1_card, hH2_card]
    have hs1 : ∑ y ∈ B, ((insert y L₁).card : ℤ) = (b : ℤ) * ((a : ℤ) + (ε₁ : ℤ) + 1) := by
      calc ∑ y ∈ B, ((insert y L₁).card : ℤ)
            = ∑ _y ∈ B, ((a : ℤ) + (ε₁ : ℤ) + 1) := Finset.sum_congr rfl fun y hy => by
              rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_compl.mp hy) (hL1_sub_H2 h)), hL1_card]
              push_cast; ring
        _ = (b : ℤ) * ((a : ℤ) + (ε₁ : ℤ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ x ∈ A, ((insert x L₂).card : ℤ) = (a : ℤ) * ((b : ℤ) + (ε₂ : ℤ) + 1) := by
      calc ∑ x ∈ A, ((insert x L₂).card : ℤ)
            = ∑ _x ∈ A, ((b : ℤ) + (ε₂ : ℤ) + 1) := Finset.sum_congr rfl fun x hx => by
              rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_compl.mp hx) (hL2_sub_H1 h)), hL2_card]
              push_cast; ring
        _ = (a : ℤ) * ((b : ℤ) + (ε₂ : ℤ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs3 : ∑ t ∈ (A ×ˢ B) ×ˢ C₀, (({t.1.1, t.1.2, t.2} : Finset α).card : ℤ) =
        3 * ((a : ℤ) * (b : ℤ) * (c₀ : ℤ)) := by
      calc ∑ t ∈ (A ×ˢ B) ×ˢ C₀, (({t.1.1, t.1.2, t.2} : Finset α).card : ℤ)
            = ∑ _t ∈ (A ×ˢ B) ×ˢ C₀, (3 : ℤ) := Finset.sum_congr rfl fun ⟨⟨x, y⟩, z⟩ ht => by
              have h1 := Finset.mem_product.mp ht; have h2 := Finset.mem_product.mp h1.1
              have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hAB_disj h2.1 (h ▸ h2.2)
              have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hAC0 h2.1 (h ▸ h1.2)
              have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hBC0 h2.2 (h ▸ h1.2)
              rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]; norm_num
        _ = 3 * ((a : ℤ) * (b : ℤ) * (c₀ : ℤ)) := by
              rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    rw [hs1, hs2, hs3]; push_cast; ring
  have hz2 : M.zPoly.coeff 2 = 3 + (a : ℤ) * (b : ℤ) + (a : ℤ) + (b : ℤ) + (c₀ : ℤ) -
      ((a : ℤ) + (b : ℤ)) * (c₀ : ℤ) + 3 * (a : ℤ) * (b : ℤ) * (c₀ : ℤ) := by
    rw [M.z2_eq_f13_sub_lines_of_isSimple hS hr, hsumH, hsumL]; ring
  rw [hz1, hz2]
  exact disc_caseA2_alg a b c₀ ha2 hb2 hC0_pos

/-- **Complete Case A (Section 5.3):** If `H₁, H₂` are adjacent hyperplanes in `G₂`
(`H₁ ∪ H₂ = univ`, `rk(H₁ ∩ H₂) = 2`) with `rk(H₁ᶜ) = rk(H₂ᶜ) = 2` in a connected simple
rank-4 matroid `M`, then `8 ≤ Δ₄(M)`. -/
lemma disc_caseA_ge_eight (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    (hconn : M.IsConnected)
    {H₁ H₂ : Finset α} (hH₁ : M.IsFlat H₁) (hH₂ : M.IsFlat H₂)
    (hH₁_rk : M.rk H₁ = 3) (hH₂_rk : M.rk H₂ = 3)
    (hU12 : H₁ ∪ H₂ = Finset.univ) (hCrk : M.rk (H₁ ∩ H₂) = 2)
    (hArk : M.rk H₁ᶜ = 2) (hBrk : M.rk H₂ᶜ = 2) :
    8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) := by
  have hle4 : M.rk (H₁ᶜ ∪ H₂ᶜ) ≤ 4 := hr ▸ M.rk_mono (Finset.subset_univ _)
  have hge3 : 3 ≤ M.rk (H₁ᶜ ∪ H₂ᶜ) := by
    have hAsubH2 : H₁ᶜ ⊆ H₂ := fun x hx => by
      rcases Finset.mem_union.mp (hU12 ▸ Finset.mem_univ x) with h | h
      · exact ((Finset.mem_compl.mp hx) h).elim
      · exact h
    have hclA_sub : M.cl H₁ᶜ ⊆ H₂ := M.cl_subset_of_isFlat hH₂ hAsubH2
    obtain ⟨y, hyB⟩ := Finset.card_pos.mp (by have := hBrk ▸ M.rk_le_card H₂ᶜ; omega : 0 < H₂ᶜ.card)
    have hy_not : y ∉ M.cl H₁ᶜ := fun h => (Finset.mem_compl.mp hyB) (hclA_sub h)
    have hlt : M.rk (M.cl H₁ᶜ) < M.rk (insert y (M.cl H₁ᶜ)) := (M.isFlat_cl H₁ᶜ) y hy_not
    have hsub : insert y (M.cl H₁ᶜ) ⊆ M.cl (H₁ᶜ ∪ H₂ᶜ) :=
      Finset.insert_subset (M.subset_cl _ (Finset.mem_union_right _ hyB))
        (M.cl_subset_of_isFlat (M.isFlat_cl _) ((Finset.subset_union_left).trans (M.subset_cl _)))
    have hle := M.rk_mono hsub
    rw [M.rk_cl] at hlt hle
    rw [hArk] at hlt
    omega
  by_cases h3 : M.rk (H₁ᶜ ∪ H₂ᶜ) = 3
  · exact M.disc_caseA1_ge_eight hS hr hconn hH₁ hH₂ hH₁_rk hH₂_rk hU12 hCrk hArk hBrk h3
  · exact M.disc_caseA2_ge_eight hS hr hconn hH₁ hH₂ hH₁_rk hH₂_rk hU12 hCrk hArk hBrk (by omega)

/-! ### 3. Section 5.4: Case B (`U₄ ≥ 2`, Two Points with `si(M / p) ≅ U_{3, 4}`) -/

/-- **Complete Case B (Section 5.4):** If two distinct points `p ≠ q` of a simple rank-4 matroid `M`
both have `si(M / p) ≅ U_{3, 4}` and `si(M / q) ≅ U_{3, 4}`, then `Δ₄(M) ≥ 28 ≥ 8`. -/
lemma disc_caseB_ge_eight (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    {p q : α} (hpq : p ≠ q)
    (hUp : Fintype.card (M.CoverAtom {p}) = 4 ∧
      ∀ S : Finset (M.CoverAtom {p}),
        (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = min 3 S.card)
    (hUq : Fintype.card (M.CoverAtom {q}) = 4 ∧
      ∀ S : Finset (M.CoverAtom {q}),
        (M.contractFlat (M.isFlat_singleton_of_isSimple hS q)).rk S = min 3 S.card) :
    8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hFp := M.isFlat_singleton_of_isSimple hS p
  have hFq := M.isFlat_singleton_of_isSimple hS q
  have hprk : M.rk {p} = 1 := M.rk_singleton_of_isSimple hS p
  have hqrk : M.rk {q} = 1 := M.rk_singleton_of_isSimple hS q
  let Np := M.contractFlat hFp
  let Nq := M.contractFlat hFq
  set L₁ := M.cl {p, q}
  have hL1_u := M.unique_line_of_ne hS hpq
  have hL1_flat : M.IsFlat L₁ := hL1_u.1
  have hL1_rk : M.rk L₁ = 2 := hL1_u.2.1
  have hpL1 : p ∈ L₁ := M.subset_cl _ (by simp)
  have hqL1 : q ∈ L₁ := M.subset_cl _ (by simp)
  have hL1_mem_p : L₁ ∈ M.slice {p} Finset.univ 1 := (M.mem_slice_iff).mpr
    ⟨hL1_flat, Finset.singleton_subset_iff.mpr hpL1, Finset.subset_univ _, by omega⟩
  have hL1_mem_q : L₁ ∈ M.slice {q} Finset.univ 1 := (M.mem_slice_iff).mpr
    ⟨hL1_flat, Finset.singleton_subset_iff.mpr hqL1, Finset.subset_univ _, by omega⟩
  let a1p : M.CoverAtom {p} := ⟨L₁, hL1_mem_p⟩
  let a1q : M.CoverAtom {q} := ⟨L₁, hL1_mem_q⟩
  -- Helper: in `U_{3, 4}`, every 2-subset of atoms is a rank-2 flat, so its lift is a hyperplane of `M`!
  have hNp_pair_flat : ∀ u v : M.CoverAtom {p}, u ≠ v →
      M.IsFlat (u.1 ∪ v.1) ∧ M.rk (u.1 ∪ v.1) = 3 := by
    intro u v huv
    have hflatS : Np.IsFlat ({u, v} : Finset (M.CoverAtom {p})) := fun w hw => by
      rw [hUp.2 {u, v}, hUp.2 (insert w {u, v}), Finset.card_insert_of_notMem hw, Finset.card_pair huv]; omega
    have hlift : M.liftCover {p} {u, v} = u.1 ∪ v.1 := by
      rw [M.liftCover_insert, M.liftCover_singleton]
    have hrk3 : M.rk (u.1 ∪ v.1) = 3 := by
      have h1 : Np.rk {u, v} = 2 := by rw [hUp.2 {u, v}, Finset.card_pair huv]; rfl
      change M.rk (M.liftCover {p} {u, v}) - M.rk {p} = 2 at h1
      have hge : 1 ≤ M.rk (u.1 ∪ v.1) := by
        have h := M.rk_mono ((((M.mem_slice_iff).mp u.2).2.1).trans (Finset.subset_union_left (s₂ := v.1)))
        rwa [hprk] at h
      rw [hlift, hprk] at h1; omega
    exact ⟨hlift ▸ M.isFlat_liftCover_of_isFlat hFp hflatS, hrk3⟩
  -- Helper: any hyperplane `H` containing `q` contains at most 2 atoms of `{q}` (since `Nq ≅ U_{3, 4}`).
  have hNq_H_le2 : ∀ H : Finset α, M.IsFlat H → M.rk H = 3 → q ∈ H →
      (M.flatToCover {q} H).card ≤ 2 := by
    intro H hH hHrk hqH
    have hS_rk : Nq.rk (M.flatToCover {q} H) = 2 := by
      change M.rk (M.liftCover {q} (M.flatToCover {q} H)) - M.rk {q} = 2
      rw [M.liftCover_flatToCover hFq hH (Finset.singleton_subset_iff.mpr hqH), hHrk, hqrk]
    rw [hUq.2] at hS_rk; omega
  -- Step 1: Every other line `L` through `p` (`L ≠ L₁`) has `(L.erase p).card = 1`!
  have hother_card1 : ∀ L : M.CoverAtom {p}, L ≠ a1p → (L.1.erase p).card = 1 := by
    intro L hne
    have hLm := (M.mem_slice_iff).mp L.2
    have hpL : p ∈ L.1 := Finset.singleton_subset_iff.mp hLm.2.1
    have hLrk : M.rk L.1 = 2 := by omega
    have hLcard2 : 2 ≤ L.1.card := hLrk ▸ M.rk_le_card L.1
    have hpos : 1 ≤ (L.1.erase p).card := by rw [Finset.card_erase_of_mem hpL]; omega
    by_contra hne1
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.1.erase p).card)
    have hx1e := Finset.mem_erase.mp hx₁; have hx2e := Finset.mem_erase.mp hx₂
    have hH := hNp_pair_flat a1p L hne.symm
    set H := L₁ ∪ L.1
    have hqH : q ∈ H := Finset.mem_union_left _ hqL1
    have hx1_notL1 : x₁ ∉ L₁ := fun h => by
      have hinter := M.coverAtom_inter_eq hFp hne
      have : x₁ ∈ ({p} : Finset α) := hinter ▸ Finset.mem_inter.mpr ⟨hx1e.2, h⟩
      exact hx1e.1 (Finset.mem_singleton.mp this)
    have hx2_notL1 : x₂ ∉ L₁ := fun h => by
      have hinter := M.coverAtom_inter_eq hFp hne
      have : x₂ ∈ ({p} : Finset α) := hinter ▸ Finset.mem_inter.mpr ⟨hx2e.2, h⟩
      exact hx2e.1 (Finset.mem_singleton.mp this)
    have hqx1 : q ≠ x₁ := fun h => hx1_notL1 (h ▸ hqL1)
    have hqx2 : q ≠ x₂ := fun h => hx2_notL1 (h ▸ hqL1)
    have hu1 := M.unique_line_of_ne hS hqx1
    have hu2 := M.unique_line_of_ne hS hqx2
    let M₁ : M.CoverAtom {q} := ⟨M.cl {q, x₁}, (M.mem_slice_iff).mpr
      ⟨hu1.1, Finset.singleton_subset_iff.mpr (M.subset_cl _ (by simp)), Finset.subset_univ _, by omega⟩⟩
    let M₂ : M.CoverAtom {q} := ⟨M.cl {q, x₂}, (M.mem_slice_iff).mpr
      ⟨hu2.1, Finset.singleton_subset_iff.mpr (M.subset_cl _ (by simp)), Finset.subset_univ _, by omega⟩⟩
    have h1_ne_M1 : a1q ≠ M₁ := fun h => by
      have hv : L₁ = M.cl {q, x₁} := congrArg Subtype.val h
      exact hx1_notL1 (hv.symm ▸ M.subset_cl _ (by simp))
    have h1_ne_M2 : a1q ≠ M₂ := fun h => by
      have hv : L₁ = M.cl {q, x₂} := congrArg Subtype.val h
      exact hx2_notL1 (hv.symm ▸ M.subset_cl _ (by simp))
    have hM1_ne_M2 : M₁ ≠ M₂ := fun h => by
      have hM1eq : M₁.1 = L.1 := by
        have hv : M.cl {q, x₁} = M.cl {q, x₂} := congrArg Subtype.val h
        have hx2M1 : x₂ ∈ M.cl {q, x₁} := hv.symm ▸ M.subset_cl _ (by simp)
        have hux := M.unique_line_of_ne hS hx12
        exact (hux.2.2 M₁.1 hu1.1 hu1.2.1 (M.subset_cl _ (by simp)) hx2M1).trans
          (hux.2.2 L.1 hLm.1 hLrk hx1e.2 hx2e.2).symm
      have hqL : q ∈ L.1 := hM1eq ▸ M.subset_cl _ (by simp)
      have hinter := M.coverAtom_inter_eq hFp hne
      have : q ∈ ({p} : Finset α) := hinter ▸ Finset.mem_inter.mpr ⟨hqL, hqL1⟩
      exact hpq (Finset.mem_singleton.mp this).symm
    have hsub3 : ({a1q, M₁, M₂} : Finset (M.CoverAtom {q})) ⊆ M.flatToCover {q} H := by
      intro A hA
      simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact Finset.subset_union_left
      · exact M.cl_subset_of_isFlat hH.1 (Finset.insert_subset hqH (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hx1e.2)))
      · exact M.cl_subset_of_isFlat hH.1 (Finset.insert_subset hqH (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hx2e.2)))
    have hc3 := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem (by simp [h1_ne_M1, h1_ne_M2]), Finset.card_pair hM1_ne_M2] at hc3
    have hle2 := hNq_H_le2 H hH.1 hH.2 hqH
    omega
  -- Step 2: `T := L₁ᶜ` has cardinality 3 and rank 3, and `{p, t}` is a cover atom of `{p}` for each `t ∈ T`!
  set T : Finset α := L₁ᶜ
  have hT_bij : ∀ t ∈ T, ({p, t} : Finset α) ∈ M.slice {p} Finset.univ 1 := by
    intro t ht
    have htL1 : t ∉ L₁ := Finset.mem_compl.mp ht
    have hpt : p ≠ t := fun h => htL1 (h ▸ hpL1)
    have hu := M.unique_line_of_ne hS hpt
    have hmem : M.cl {p, t} ∈ M.slice {p} Finset.univ 1 := (M.mem_slice_iff).mpr
      ⟨hu.1, Finset.singleton_subset_iff.mpr (M.subset_cl _ (by simp)), Finset.subset_univ _, by omega⟩
    let a : M.CoverAtom {p} := ⟨M.cl {p, t}, hmem⟩
    have hne : a ≠ a1p := fun h => by
      have hv : M.cl {p, t} = L₁ := congrArg Subtype.val h
      exact htL1 (hv ▸ M.subset_cl _ (by simp))
    have hc1 := hother_card1 a hne
    have ht_er : t ∈ a.1.erase p := Finset.mem_erase.mpr ⟨hpt.symm, M.subset_cl _ (by simp)⟩
    have her_eq : a.1.erase p = {t} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ht_er) (by simp [hc1])).symm
    have hp_a : p ∈ a.1 := M.subset_cl _ (by simp)
    have ha_eq : a.1 = {p, t} := by rw [← Finset.insert_erase hp_a, her_eq]
    exact ha_eq ▸ hmem
  have hT_card : T.card = 3 := by
    have hbij : T.card = ((Finset.univ : Finset (M.CoverAtom {p})).erase a1p).card := by
      refine Finset.card_bij (fun t ht => ⟨{p, t}, hT_bij t ht⟩) ?_ ?_ ?_
      · intro t ht
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
        have hv : ({p, t} : Finset α) = L₁ := congrArg Subtype.val heq
        exact (Finset.mem_compl.mp ht) (hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : p ≠ t₁ := fun h => (Finset.mem_compl.mp ht₁) (h ▸ hpL1)
        have h2 : p ≠ t₂ := fun h => (Finset.mem_compl.mp ht₂) (h ▸ hpL1)
        have hv : ({p, t₁} : Finset α) = {p, t₂} := congrArg Subtype.val heq
        have := congrArg (fun s => s.erase p) hv
        simp only [Finset.erase_insert (by simp [h1] : p ∉ ({t₁} : Finset α)),
          Finset.erase_insert (by simp [h2] : p ∉ ({t₂} : Finset α))] at this
        exact Finset.singleton_injective this
      · intro a ha
        have hne := (Finset.mem_erase.mp ha).1
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hother_card1 a hne)
        have htm : t ∈ a.1.erase p := ht ▸ Finset.mem_singleton_self t
        have htL1 : t ∉ L₁ := fun h => by
          have hinter := M.coverAtom_inter_eq hFp hne
          have : t ∈ ({p} : Finset α) := hinter ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp htm).2, h⟩
          exact (Finset.mem_erase.mp htm).1 (Finset.mem_singleton.mp this)
        have hp_a : p ∈ a.1 := Finset.singleton_subset_iff.mp ((M.mem_slice_iff).mp a.2).2.1
        refine ⟨t, Finset.mem_compl.mpr htL1, Subtype.ext ?_⟩
        dsimp only; rw [← Finset.insert_erase hp_a, ht]
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ a1p), Finset.card_univ, hUp.1]
  have hT_rk : M.rk T = 3 := by
    have hle : M.rk T ≤ 3 := hT_card ▸ M.rk_le_card T
    by_contra hlt
    have hge : 4 ≤ M.rk (insert p T) := by
      let S : Finset (M.CoverAtom {p}) := (Finset.univ : Finset (M.CoverAtom {p})).erase a1p
      have hScard : S.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hUp.1]
      have hSrk : Np.rk S = 3 := by rw [hUp.2 S, hScard]; rfl
      change M.rk (M.liftCover {p} S) - M.rk {p} = 3 at hSrk
      have hsub : M.liftCover {p} S ⊆ insert p T := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_biUnion.mp hx with ⟨a, haS, hxa⟩
          by_cases hxp : x = p
          · exact hxp ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_compl.mpr fun hxL1 => ?_)
            have hinter := M.coverAtom_inter_eq hFp (Finset.mem_erase.mp haS).1
            exact hxp (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hxa, hxL1⟩))
      have := M.rk_mono hsub; omega
    have hle1 := M.rk_insert_le_add_one T p
    omega
  -- Special hyperplanes: `insert t L₁` (`t ∈ T`), `{p, t₁, t₂}` (`t₁ ≠ t₂ ∈ T`), and `H₀ = M.cl T`.
  have hHt_flat : ∀ t ∈ T, M.IsFlat (insert t L₁) ∧ M.rk (insert t L₁) = 3 := by
    intro t ht
    let atp : M.CoverAtom {p} := ⟨{p, t}, hT_bij t ht⟩
    have hne : a1p ≠ atp := fun h => by
      have hv : L₁ = {p, t} := congrArg Subtype.val h
      exact (Finset.mem_compl.mp ht) (hv.symm ▸ by simp)
    have hU : L₁ ∪ {p, t} = insert t L₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with h | rfl | rfl; exact Or.inr h; exact Or.inr hpL1; exact Or.inl rfl,
        fun h => by rcases h with rfl | h; exact Or.inr (Or.inr rfl); exact Or.inl h⟩
    have hf := hNp_pair_flat a1p atp hne
    rwa [show a1p.1 ∪ atp.1 = insert t L₁ from hU] at hf
  have hT2_flat : ∀ S ∈ T.powersetCard 2, M.IsFlat S ∧ M.rk S = 2 := by
    intro S hSmem
    obtain ⟨hST, hS2⟩ := Finset.mem_powersetCard.mp hSmem
    obtain ⟨t₁, t₂, ht12, rfl⟩ := Finset.card_eq_two.mp hS2
    have ht1 : t₁ ∈ T := hST (by simp); have ht2 : t₂ ∈ T := hST (by simp)
    let a1 : M.CoverAtom {p} := ⟨{p, t₁}, hT_bij t₁ ht1⟩
    let a2 : M.CoverAtom {p} := ⟨{p, t₂}, hT_bij t₂ ht2⟩
    have hne : a1 ≠ a2 := fun h => by
      have hv : ({p, t₁} : Finset α) = {p, t₂} := congrArg Subtype.val h
      have hm : t₁ ∈ ({p, t₂} : Finset α) := hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact (Finset.mem_compl.mp ht1) hpL1
      · exact ht12 (Finset.mem_singleton.mp hm)
    have hH12 := hNp_pair_flat a1 a2 hne
    have hU : a1.1 ∪ a2.1 = {p, t₁, t₂} := by
      ext x; simp only [a1, a2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hU] at hH12
    have hrk2 := M.rk_pair_of_isSimple hS ht12
    refine ⟨fun w hw => ?_, hrk2⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {t₁, t₂} := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {t₁, t₂}); omega
    have hwH : w ∈ ({p, t₁, t₂} : Finset α) := M.cl_subset_of_isFlat hH12.1 (by intro z hz; simp at hz ⊢; tauto) hw_cl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwH
    rcases hwH with rfl | rfl | rfl
    · have hsub : ({w, t₁, t₂} : Finset α) ⊆ M.cl {t₁, t₂} :=
        Finset.insert_subset hw_cl (M.subset_cl _)
      have := M.rk_mono hsub; rw [M.rk_cl, hrk2] at this; omega
    · exact hw (by simp)
    · exact hw (by simp)
  have hUT_flat : ∀ u ∈ L₁, ∀ t ∈ T, M.IsFlat ({u, t} : Finset α) ∧ M.rk ({u, t} : Finset α) = 2 := by
    intro u huL1 t htT
    have hut : u ≠ t := fun h => (Finset.mem_compl.mp htT) (h ▸ huL1)
    have hrk2 := M.rk_pair_of_isSimple hS hut
    refine ⟨fun w hw => ?_, hrk2⟩
    by_contra hle
    have hw_cl : w ∈ M.cl {u, t} := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w {u, t}); omega
    have hHt := hHt_flat t htT
    have hwHt : w ∈ insert t L₁ := M.cl_subset_of_isFlat hHt.1
      (Finset.insert_subset (Finset.mem_insert_of_mem huL1) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))) hw_cl
    rcases Finset.mem_insert.mp hwHt with rfl | hwL1
    · exact hw (by simp)
    · have hwu : w ≠ u := fun h => hw (by simp [h])
      have hL1eq := (M.unique_line_of_ne hS hwu.symm).2.2 L₁ hL1_flat hL1_rk huL1 hwL1
      have hsub : L₁ ⊆ M.cl {u, t} := hL1eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (by simp)) (Finset.singleton_subset_iff.mpr hw_cl))
      have heq := M.eq_of_subset_of_rk_eq hL1_flat hsub (by rw [hL1_rk, M.rk_cl, hrk2])
      exact (Finset.mem_compl.mp htT) (heq ▸ M.subset_cl _ (by simp))
  -- Exact classification of all lines `L₂_set`.
  let E_LT := (L₁ ×ˢ T).image (fun x => ({x.1, x.2} : Finset α))
  let E_T2 := T.powersetCard 2
  have hL2_eq_set : M.slice M.botFlat Finset.univ 2 = insert L₁ (E_LT ∪ E_T2) := by
    ext L
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
      true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product, E_LT, E_T2]
    constructor
    · rintro ⟨hL, hrkL⟩
      by_cases h1 : 2 ≤ (L ∩ L₁).card
      · left
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (L ∩ L₁).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        have := M.unique_line_of_ne hS huv
        exact (this.2.2 L hL hrkL hu1.1 hv1.1).trans (this.2.2 L₁ hL1_flat hL1_rk hu1.2 hv1.2).symm
      right
      have hL2 : 2 ≤ L.card := hrkL ▸ M.rk_le_card L
      obtain ⟨u, huL, v, hvL, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      by_cases hu1 : u ∈ L₁
      · left
        have hv1 : v ∉ L₁ := fun hv1 => by
          have hsub : ({u, v} : Finset α) ⊆ L ∩ L₁ := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_inter.mpr ⟨huL, hu1⟩
            · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hvL, hv1⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; omega
        have hvT : v ∈ T := Finset.mem_compl.mpr hv1
        exact ⟨(u, v), ⟨hu1, hvT⟩, M.eq_of_subset_of_rk_eq (hUT_flat u hu1 v hvT).1
          (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hUT_flat u hu1 v hvT).2, hrkL])⟩
      · by_cases hv1 : v ∈ L₁
        · left
          have huT : u ∈ T := Finset.mem_compl.mpr hu1
          exact ⟨(v, u), ⟨hv1, huT⟩, M.eq_of_subset_of_rk_eq (hUT_flat v hv1 u huT).1
            (Finset.insert_subset hvL (Finset.singleton_subset_iff.mpr huL)) (by rw [(hUT_flat v hv1 u huT).2, hrkL])⟩
        · right
          have hmem : ({u, v} : Finset α) ∈ T.powersetCard 2 := Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset (Finset.mem_compl.mpr hu1) (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hv1)),
             Finset.card_pair huv⟩
          have heq := M.eq_of_subset_of_rk_eq (hT2_flat {u, v} hmem).1
            (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hvL)) (by rw [(hT2_flat {u, v} hmem).2, hrkL])
          exact heq ▸ hmem
    · rintro (rfl | (⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ | hS2))
      · exact ⟨hL1_flat, hL1_rk⟩
      · exact hUT_flat u hu t ht
      · exact hT2_flat L hS2
  -- Analyze `H₀ := M.cl T`: `p ∉ H₀`, `q ∉ H₀`, `ε := (H₀ ∩ L₁).card ≤ 1`!
  set H₀ := M.cl T
  have hH0_flat : M.IsFlat H₀ := M.isFlat_cl T
  have hH0_rk : M.rk H₀ = 3 := by rw [M.rk_cl, hT_rk]
  have hp_notH0 : p ∉ H₀ := fun hpH0 => by
    have hsub : insert p T ⊆ H₀ := Finset.insert_subset hpH0 (M.subset_cl T)
    let S : Finset (M.CoverAtom {p}) := (Finset.univ : Finset (M.CoverAtom {p})).erase a1p
    have hScard : S.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hUp.1]
    have hSrk : Np.rk S = 3 := by rw [hUp.2 S, hScard]; rfl
    change M.rk (M.liftCover {p} S) - M.rk {p} = 3 at hSrk
    have hlift_sub : M.liftCover {p} S ⊆ insert p T := by
      intro x hx; rcases Finset.mem_union.mp hx with hx | hx
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_biUnion.mp hx with ⟨a, haS, hxa⟩
        by_cases hxp : x = p
        · exact hxp ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_compl.mpr fun hxL1 => ?_)
          have hinter := M.coverAtom_inter_eq hFp (Finset.mem_erase.mp haS).1
          exact hxp (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hxa, hxL1⟩))
    have := M.rk_mono (hlift_sub.trans hsub); omega
  have hq_notH0 : q ∉ H₀ := fun hqH0 => by
    have h3 : 3 ≤ (M.flatToCover {q} H₀).card := by
      have hTsub : T.image (fun t => ({q, t} : Finset α)) ⊆ (M.flatToCover {q} H₀).image Subtype.val := by
        intro L hL
        rcases Finset.mem_image.mp hL with ⟨t, htT, rfl⟩
        have hf := hUT_flat q hqL1 t htT
        have hmem : ({q, t} : Finset α) ∈ M.slice {q} Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨hf.1, Finset.singleton_subset_iff.mpr (by simp), Finset.subset_univ _, by omega⟩
        refine Finset.mem_image.mpr ⟨⟨{q, t}, hmem⟩, ?_, rfl⟩
        simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.insert_subset hqH0 (Finset.singleton_subset_iff.mpr (M.subset_cl T htT))
      have hc := Finset.card_le_card hTsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
      have hinj : Set.InjOn (fun t => ({q, t} : Finset α)) (T : Set α) := fun t₁ ht₁ t₂ ht₂ heq => by
        dsimp only at heq
        have h1 : q ≠ t₁ := fun h => (Finset.mem_compl.mp ht₁) (h ▸ hqL1)
        have h2 : q ≠ t₂ := fun h => (Finset.mem_compl.mp ht₂) (h ▸ hqL1)
        have := congrArg (fun s => s.erase q) heq
        simp only [Finset.erase_insert (by simp [h1] : q ∉ ({t₁} : Finset α)),
          Finset.erase_insert (by simp [h2] : q ∉ ({t₂} : Finset α))] at this
        exact Finset.singleton_injective this
      rw [Finset.card_image_of_injOn hinj, hT_card] at hc; exact hc
    have hle2 := hNq_H_le2 H₀ hH0_flat hH0_rk hqH0
    omega
  set P₀ := H₀ ∩ L₁
  set R := L₁ \ P₀
  have hP0_le1 : P₀.card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < P₀.card)
    have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
    have hL1eq := (M.unique_line_of_ne hS huv).2.2 L₁ hL1_flat hL1_rk hu1.2 hv1.2
    exact hp_notH0 (M.cl_subset_of_isFlat hH0_flat (Finset.insert_subset hu1.1 (Finset.singleton_subset_iff.mpr hv1.1)) (hL1eq ▸ hpL1))
  have hH0_eq : H₀ = T ∪ P₀ := by
    ext x; simp only [Finset.mem_union, P₀, Finset.mem_inter]
    constructor
    · intro hxH0; by_cases hx1 : x ∈ L₁
      · exact Or.inr ⟨hxH0, hx1⟩
      · exact Or.inl (Finset.mem_compl.mpr hx1)
    · rintro (hxT | ⟨hxH0, _⟩); exact M.subset_cl T hxT; exact hxH0
  have hR_ge2 : 2 ≤ R.card := by
    have hsub : ({p, q} : Finset α) ⊆ R := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_sdiff.mpr ⟨hpL1, fun h => hp_notH0 (Finset.mem_inter.mp h).1⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_sdiff.mpr ⟨hqL1, fun h => hq_notH0 (Finset.mem_inter.mp h).1⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hpq] at this
  -- Classify all hyperplanes `L₃_set` uniformly for `ε = P₀.card ∈ {0, 1}`!
  have hRuS_flat : ∀ u ∈ R, ∀ S ∈ T.powersetCard 2, M.IsFlat (insert u S) ∧ M.rk (insert u S) = 3 := by
    intro u huR S hSmem
    have huL1 := (Finset.mem_sdiff.mp huR).1; have huP0 := (Finset.mem_sdiff.mp huR).2
    have hSf := hT2_flat S hSmem
    have hST := (Finset.mem_powersetCard.mp hSmem).1
    have huS : u ∉ S := fun h => (Finset.mem_compl.mp (hST h)) huL1
    have hrk3 : M.rk (insert u S) = 3 := by
      have h1 := hSf.1 u huS; have h2 := M.rk_insert_le_add_one S u; omega
    refine ⟨fun w hw => ?_, hrk3⟩
    by_contra hle
    have hw_cl : w ∈ M.cl (insert u S) := by rw [M.mem_cl_iff]; have := M.rk_mono (Finset.subset_insert w (insert u S)); omega
    have hcl_rk : M.rk (M.cl (insert u S)) = 3 := by rw [M.rk_cl, hrk3]
    by_cases hwL1 : w ∈ L₁
    · have hwu : w ≠ u := fun h => hw (by simp [h])
      have hL1sub : L₁ ⊆ M.cl (insert u S) :=
        (M.unique_line_of_ne hS hwu.symm).2.2 L₁ hL1_flat hL1_rk huL1 hwL1 ▸
          M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self _ _)) (Finset.singleton_subset_iff.mpr hw_cl))
      obtain ⟨t₁, t₂, ht12, hSeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hSmem).2
      have ht1T : t₁ ∈ T := hST (hSeq ▸ by simp)
      have ht2T : t₂ ∈ T := hST (hSeq ▸ by simp)
      have hHt1 := hHt_flat t₁ ht1T
      have hsub1 : insert t₁ L₁ ⊆ M.cl (insert u S) :=
        Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_of_mem (hSeq ▸ by simp))) hL1sub
      have heq1 : insert t₁ L₁ = M.cl (insert u S) := M.eq_of_subset_of_rk_eq hHt1.1 hsub1 (by omega)
      have ht2_in : t₂ ∈ insert t₁ L₁ := heq1 ▸ M.subset_cl _ (Finset.mem_insert_of_mem (hSeq ▸ by simp))
      rcases Finset.mem_insert.mp ht2_in with h | h
      · exact ht12 h.symm
      · exact (Finset.mem_compl.mp ht2T) h
    · have hwT : w ∈ T := Finset.mem_compl.mpr hwL1
      have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
      have hTsub : T ⊆ insert w S := by
        have hsub : insert w S ⊆ T := Finset.insert_subset hwT hST
        have hc : (insert w S).card = 3 := by rw [Finset.card_insert_of_notMem hwS, (Finset.mem_powersetCard.mp hSmem).2]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm ▸ Finset.Subset.refl T
      have hH0sub : H₀ ⊆ M.cl (insert u S) := M.cl_subset_of_isFlat (M.isFlat_cl _)
        (hTsub.trans (Finset.insert_subset hw_cl ((Finset.subset_insert u S).trans (M.subset_cl _))))
      have heq0 : H₀ = M.cl (insert u S) := M.eq_of_subset_of_rk_eq hH0_flat hH0sub (by omega)
      exact huP0 (Finset.mem_inter.mpr ⟨heq0 ▸ M.subset_cl _ (Finset.mem_insert_self _ _), huL1⟩)
  let F_L1T := T.image (fun t => insert t L₁)
  let F_RT2 := (R ×ˢ T.powersetCard 2).image (fun p => insert p.1 p.2)
  have hL3_eq_set : M.slice M.botFlat Finset.univ 3 = insert H₀ (F_L1T ∪ F_RT2) := by
    ext H
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
      true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product, F_L1T, F_RT2]
    constructor
    · rintro ⟨hH, hrkH⟩
      by_cases hTH : T ⊆ H
      · left
        exact (M.eq_of_subset_of_rk_eq hH0_flat (M.cl_subset_of_isFlat hH hTH) (by omega)).symm
      right
      by_cases hL1H : L₁ ⊆ H
      · left
        have hne : L₁ ≠ H := fun h => by rw [← h] at hrkH; omega
        obtain ⟨t, htH, htL1⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hL1H h))
        have htT : t ∈ T := Finset.mem_compl.mpr htL1
        exact ⟨t, htT, M.eq_of_subset_of_rk_eq (hHt_flat t htT).1 (Finset.insert_subset htH hL1H) (by rw [(hHt_flat t htT).2, hrkH])⟩
      right
      have hcapL1 : (H ∩ L₁).card ≤ 1 := by
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (H ∩ L₁).card)
        have hu1 := Finset.mem_inter.mp hu; have hv1 := Finset.mem_inter.mp hv
        exact hL1H ((M.unique_line_of_ne hS huv).2.2 L₁ hL1_flat hL1_rk hu1.2 hv1.2 ▸
          M.cl_subset_of_isFlat hH (Finset.insert_subset hu1.1 (Finset.singleton_subset_iff.mpr hv1.1)))
      have hcapT : (H ∩ T).card ≤ 2 := by
        by_contra hgt
        have hsub : T ⊆ H ∩ T := (Finset.eq_of_subset_of_card_le (s := H ∩ T) (t := T) Finset.inter_subset_right (by omega)).symm ▸ Finset.Subset.refl T
        exact hTH (hsub.trans Finset.inter_subset_left)
      have hH_part : H = (H ∩ L₁) ∪ (H ∩ T) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, T, Finset.mem_compl]; tauto
      have hH3 : 3 ≤ H.card := hrkH ▸ M.rk_le_card H
      have hsum : H.card ≤ (H ∩ L₁).card + (H ∩ T).card := by
        conv_lhs => rw [hH_part]
        exact Finset.card_union_le _ _
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (H ∩ L₁).card = 1)
      have hu1 := Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)
      have hSmem : H ∩ T ∈ T.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩
      have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨hu1.2, fun huP0 => by
        have hsub0 : insert u (H ∩ T) ⊆ H₀ := Finset.insert_subset (Finset.mem_inter.mp huP0).1
          (Finset.inter_subset_right.trans (M.subset_cl T))
        have hHeq : H = insert u (H ∩ T) := by
          conv_lhs => rw [hH_part, hu, Finset.singleton_union]
        have heq0 : H = H₀ := M.eq_of_subset_of_rk_eq hH (hHeq ▸ hsub0) (by omega)
        exact hTH (heq0 ▸ M.subset_cl T)⟩
      refine ⟨(u, H ∩ T), ⟨huR, hSmem⟩, ?_⟩
      dsimp only
      rw [← Finset.singleton_union, ← hu, ← hH_part]
    · rintro (rfl | (⟨t, htT, rfl⟩ | ⟨⟨u, S⟩, ⟨huR, hSmem⟩, rfl⟩))
      · exact ⟨hH0_flat, hH0_rk⟩
      · exact hHt_flat t htT
      · exact hRuS_flat u huR S hSmem
  -- Evaluate exact counts & sums in Case B!
  set ℓ : ℕ := L₁.card
  set ε : ℕ := P₀.card
  have hℓ2 : 2 ≤ ℓ := hL1_rk ▸ M.rk_le_card L₁
  have hR_card : R.card + ε = ℓ := Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have hL1T_disj : Disjoint L₁ T := disjoint_compl_right
  have hH0_card : H₀.card = 3 + ε := by
    rw [hH0_eq, Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hL1T_disj.symm), hT_card]
  have hLT_inj : Set.InjOn (fun x : α × α => ({x.1, x.2} : Finset α)) ((L₁ ×ˢ T : Finset (α × α)) : Set (α × α)) := by
    rintro ⟨u₁, t₁⟩ h1 ⟨u₂, t₂⟩ h2 heq
    dsimp only at heq
    have h1' := Finset.mem_product.mp h1; have h2' := Finset.mem_product.mp h2
    have hu1 : u₁ ∈ ({u₂, t₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
    have ht1 : t₁ ∈ ({u₂, t₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have eu : u₁ = u₂ := by
      rcases Finset.mem_insert.mp hu1 with rfl | h
      · rfl
      · exact (Finset.disjoint_left.mp hL1T_disj h1'.1 (Finset.mem_singleton.mp h ▸ h2'.2)).elim
    have et : t₁ = t₂ := by
      rcases Finset.mem_insert.mp ht1 with h | h
      · exact (Finset.disjoint_left.mp hL1T_disj (h ▸ h2'.1) h1'.2).elim
      · exact Finset.mem_singleton.mp h
    exact Prod.ext eu et
  have hd_LT_T2 : Disjoint E_LT E_T2 := Finset.disjoint_left.mpr fun L h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨⟨u, t⟩, hp, rfl⟩
    exact Finset.disjoint_left.mp hL1T_disj (Finset.mem_product.mp hp).1
      ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self _ _))
  have hL1_not_E : L₁ ∉ E_LT ∪ E_T2 := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_powersetCard, E_LT, E_T2]
    rintro (⟨⟨u, t⟩, ⟨_, htT⟩, heq⟩ | ⟨hsub, _⟩)
    · exact Finset.disjoint_left.mp hL1T_disj (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) htT
    · exact Finset.disjoint_left.mp hL1T_disj hpL1 (hsub hpL1)
  have hsumL : ∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1) = 4 * (ℓ : ℤ) + 2 := by
    rw [hL2_eq_set, Finset.sum_insert hL1_not_E, Finset.sum_union hd_LT_T2, Finset.sum_image hLT_inj]
    have hs1 : ∑ x ∈ L₁ ×ˢ T, ((({x.1, x.2} : Finset α).card : ℤ) - 1) = 3 * (ℓ : ℤ) := by
      calc ∑ x ∈ L₁ ×ˢ T, ((({x.1, x.2} : Finset α).card : ℤ) - 1)
            = ∑ _x ∈ L₁ ×ˢ T, (1 : ℤ) := Finset.sum_congr rfl fun ⟨u, t⟩ hp => by
              have hne : u ≠ t := fun h => Finset.disjoint_left.mp hL1T_disj (Finset.mem_product.mp hp).1 (h ▸ (Finset.mem_product.mp hp).2)
              rw [Finset.card_pair hne]; norm_num
        _ = 3 * (ℓ : ℤ) := by rw [Finset.sum_const, Finset.card_product, hT_card, nsmul_eq_mul]; push_cast; ring
    have hs2 : ∑ S ∈ T.powersetCard 2, ((S.card : ℤ) - 1) = 3 := by
      calc ∑ S ∈ T.powersetCard 2, ((S.card : ℤ) - 1)
            = ∑ _S ∈ T.powersetCard 2, (1 : ℤ) := Finset.sum_congr rfl fun S hS => by
              rw [(Finset.mem_powersetCard.mp hS).2]; norm_num
        _ = 3 := by rw [Finset.sum_const, Finset.card_powersetCard, hT_card]; decide
    rw [hs1, hs2]; ring
  have hFL1T_inj : Set.InjOn (fun t => insert t L₁) (T : Set α) := fun t₁ ht₁ t₂ ht₂ heq => by
    dsimp only at heq
    have : t₁ ∈ insert t₂ L₁ := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp this with rfl | h
    · rfl
    · exact (Finset.disjoint_left.mp hL1T_disj h ht₁).elim
  have hFRT2_inj : Set.InjOn (fun p : α × Finset α => insert p.1 p.2)
      (((R ×ˢ T.powersetCard 2) : Finset (α × Finset α)) : Set (α × Finset α)) := by
    rintro ⟨u₁, S₁⟩ h1 ⟨u₂, S₂⟩ h2 heq
    dsimp only at heq
    have h1' := Finset.mem_product.mp h1; have h2' := Finset.mem_product.mp h2
    have hu1L1 : u₁ ∈ L₁ := (Finset.mem_sdiff.mp h1'.1).1
    have hu2L1 : u₂ ∈ L₁ := (Finset.mem_sdiff.mp h2'.1).1
    have hS1T : S₁ ⊆ T := (Finset.mem_powersetCard.mp h1'.2).1
    have hS2T : S₂ ⊆ T := (Finset.mem_powersetCard.mp h2'.2).1
    have eu : u₁ = u₂ := by
      have : u₁ ∈ insert u₂ S₂ := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with rfl | h
      · rfl
      · exact (Finset.disjoint_left.mp hL1T_disj hu1L1 (hS2T h)).elim
    have eS : S₁ = S₂ := by
      subst eu
      have h1not : u₁ ∉ S₁ := fun h => Finset.disjoint_left.mp hL1T_disj hu1L1 (hS1T h)
      have h2not : u₁ ∉ S₂ := fun h => Finset.disjoint_left.mp hL1T_disj hu1L1 (hS2T h)
      have := congrArg (fun s => s.erase u₁) heq
      rwa [Finset.erase_insert h1not, Finset.erase_insert h2not] at this
    exact Prod.ext eu eS
  have hd_F : Disjoint F_L1T F_RT2 := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨u, S⟩, hp, heq⟩
    have hsub : L₁ ⊆ insert u S := (Finset.subset_insert t L₁).trans (by rw [heq])
    obtain ⟨v, hvL1, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < ℓ) u
    rcases Finset.mem_insert.mp (hsub hvL1) with rfl | h
    · exact hvu rfl
    · exact Finset.disjoint_left.mp hL1T_disj hvL1 ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).1 h)
  have hH0_not_F : H₀ ∉ F_L1T ∪ F_RT2 := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, F_L1T, F_RT2]
    rintro (⟨t, _, heq⟩ | ⟨⟨u, S⟩, ⟨huR, _⟩, heq⟩)
    · exact hp_notH0 (heq ▸ Finset.mem_insert_of_mem hpL1)
    · exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_inter.mpr ⟨heq ▸ Finset.mem_insert_self _ _, (Finset.mem_sdiff.mp huR).1⟩)
  have hT2_card : (T.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hT_card]; decide
  have hz1 : M.zPoly.coeff 1 = 3 * (ℓ : ℤ) + 4 - 3 * (ε : ℤ) := by
    rw [M.z1_eq_W3_of_isSimple hS hr, hL3_eq_set,
      Finset.card_insert_of_notMem hH0_not_F, Finset.card_union_of_disjoint hd_F,
      Finset.card_image_of_injOn hFL1T_inj, Finset.card_image_of_injOn hFRT2_inj,
      Finset.card_product, hT_card, hT2_card]
    have : (R.card : ℤ) = (ℓ : ℤ) - (ε : ℤ) := by omega
    push_cast; linarith
  have hsumH : ∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ) =
      12 * (ℓ : ℤ) + 6 - 8 * (ε : ℤ) := by
    rw [hL3_eq_set, Finset.sum_insert hH0_not_F, Finset.sum_union hd_F,
      Finset.sum_image hFL1T_inj, Finset.sum_image hFRT2_inj, hH0_card]
    have hs1 : ∑ t ∈ T, ((insert t L₁).card : ℤ) = 3 * ((ℓ : ℤ) + 1) := by
      calc ∑ t ∈ T, ((insert t L₁).card : ℤ)
            = ∑ _t ∈ T, ((ℓ : ℤ) + 1) := Finset.sum_congr rfl fun t ht => by
              rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp ht)]; push_cast; ring
        _ = 3 * ((ℓ : ℤ) + 1) := by rw [Finset.sum_const, hT_card, nsmul_eq_mul]; push_cast; ring
    have hs2 : ∑ p ∈ R ×ˢ T.powersetCard 2, ((insert p.1 p.2).card : ℤ) = 9 * (R.card : ℤ) := by
      calc ∑ p ∈ R ×ˢ T.powersetCard 2, ((insert p.1 p.2).card : ℤ)
            = ∑ _p ∈ R ×ˢ T.powersetCard 2, (3 : ℤ) := Finset.sum_congr rfl fun ⟨u, S⟩ hp => by
              have h1 := Finset.mem_product.mp hp
              have hnot : u ∉ S := fun h => Finset.disjoint_left.mp hL1T_disj
                (Finset.mem_sdiff.mp h1.1).1 ((Finset.mem_powersetCard.mp h1.2).1 h)
              rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp h1.2).2]; norm_num
        _ = 9 * (R.card : ℤ) := by
              rw [Finset.sum_const, Finset.card_product, hT2_card, nsmul_eq_mul]; push_cast; ring
    have : (R.card : ℤ) = (ℓ : ℤ) - (ε : ℤ) := by omega
    rw [hs1, hs2]; push_cast; linarith
  have hz2 : M.zPoly.coeff 2 = 8 * (ℓ : ℤ) + 4 - 8 * (ε : ℤ) := by
    rw [M.z2_eq_f13_sub_lines_of_isSimple hS hr, hsumH, hsumL]; ring
  rw [hz1, hz2]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP0_le1 with hε0 | hε1
  · rw [hε0]; push_cast
    have hℓz : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ2
    nlinarith
  · rw [hε1]; push_cast
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓz : (3 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ3
    nlinarith

end ZmRank5RealRoots.FinMatroid

