module

public import ZmRank5RealRoots.Rank3Base
public import ZmRank5RealRoots.Contraction

/-!
# Elementary Proof of Rank-4 `γ`-Positivity (`γ₂(M) ≥ 0`)

Proves Proposition 3.2 (`zPoly_rank4_gamma2_nonneg`): for every finite matroid `M` of rank `4`,
`γ₂(M) = z₂(M) - 2 z₁(M) + 2 ≥ 0`, via:
1. Reduction to simple matroids (`M.simplify`).
2. Exact formula `γ₂(M) = 2 + ∑_{H ∈ L₃} (|H| - 2) - ∑_{L ∈ L₂} (|L| - 1)` for simple rank-4 `M`.
3. Coloop base case: `γ₂(M) = 0`, `z₁(M) = w + 1`, `z₂(M) = 2 w` (also reused in `Discriminant.lean`).
4. Single-element deletion induction: `γ₂(M) - γ₂(M \ e) ≥ W₂(M/e) - W₁(M/e) ≥ 0` via
   `rank3_points_le_lines`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Simple Matroid Basic Flat & Double-Counting Helpers -/

lemma rk_singleton_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (x : α) :
    M.rk {x} = 1 := by
  simpa using hS {x} (by simp)

lemma isFlat_singleton_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (x : α) :
    M.IsFlat {x} := by
  intro y hy
  have hne : y ≠ x := fun h => hy (by simp [h])
  have h1 : M.rk {x} = 1 := M.rk_singleton_of_isSimple hS x
  have h2 : M.rk (insert y {x}) = 2 := by
    have hc : (insert y ({x} : Finset α)).card = 2 := Finset.card_pair hne
    rw [hS _ (by omega), hc]
  omega

lemma slice_one_eq_image_singleton_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.slice M.botFlat Finset.univ 1 = Finset.univ.image (fun x : α => ({x} : Finset α)) := by
  rw [M.botFlat_eq_empty_of_isSimple hS]
  ext F
  simp only [mem_slice_iff, M.rk_empty, zero_add, Finset.empty_subset, Finset.subset_univ,
    true_and, Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro ⟨hF, hrk⟩
    have hne : F.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hrk ▸ M.rk_le_card F))
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    exact M.eq_of_subset_of_rk_eq (M.isFlat_singleton_of_isSimple hS x)
      (Finset.singleton_subset_iff.mpr hx) (by rw [M.rk_singleton_of_isSimple hS x, hrk])
  · rintro ⟨x, rfl⟩
    exact ⟨M.isFlat_singleton_of_isSimple hS x, M.rk_singleton_of_isSimple hS x⟩

lemma slice_bot_one_card_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (F : Finset α)
    (_hF : M.IsFlat F) :
    (M.slice M.botFlat F 1).card = F.card := by
  have heq : M.slice M.botFlat F 1 = F.image (fun x : α => ({x} : Finset α)) := by
    rw [M.botFlat_eq_empty_of_isSimple hS]
    ext P
    simp only [mem_slice_iff, M.rk_empty, zero_add, Finset.empty_subset, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨_, hPF, hrk⟩
      have hpos : 0 < P.card := by have := M.rk_le_card P; omega
      obtain ⟨x, hxP⟩ := Finset.card_pos.mp hpos
      refine ⟨x, hPF hxP, ?_⟩
      exact M.eq_of_subset_of_rk_eq (M.isFlat_singleton_of_isSimple hS x)
        (Finset.singleton_subset_iff.mpr hxP) (by rw [M.rk_singleton_of_isSimple hS x, hrk])
    · rintro ⟨x, hxF, rfl⟩
      exact ⟨M.isFlat_singleton_of_isSimple hS x, Finset.singleton_subset_iff.mpr hxF,
        M.rk_singleton_of_isSimple hS x⟩
  rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective]

lemma gamma2_formula_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4) :
    M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 =
      2 + (∑ H ∈ M.slice M.botFlat Finset.univ 3, ((H.card : ℤ) - 2)) -
        (∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1)) := by
  rw [M.zPoly_coeff_two (by omega), M.zPoly_coeff_one (by omega), hr]
  simp only [show 4 - 1 = 3 by decide, show 4 - 2 = 2 by decide, show 4 - 3 = 1 by decide]
  have hf13 : ∑ P ∈ M.slice M.botFlat Finset.univ 1, ((M.slice P Finset.univ 2).card : ℤ) =
      ∑ H ∈ M.slice M.botFlat Finset.univ 3, (H.card : ℤ) := by
    have hsw := M.sum_slice_swap M.botFlat Finset.univ 1 3 (by decide) (fun _ _ => (1 : ℤ))
    simp only [show 3 - 1 = 2 by decide, Finset.sum_const, nsmul_eq_mul, mul_one] at hsw
    rw [← hsw]
    refine Finset.sum_congr rfl fun H hH => ?_
    exact_mod_cast M.slice_bot_one_card_of_isSimple hS H ((M.mem_slice_iff).mp hH).1
  have hf12 : ∑ P ∈ M.slice M.botFlat Finset.univ 1, ((M.slice P Finset.univ 1).card : ℤ) =
      ∑ L ∈ M.slice M.botFlat Finset.univ 2, (L.card : ℤ) := by
    have hsw := M.sum_slice_swap M.botFlat Finset.univ 1 2 (by decide) (fun _ _ => (1 : ℤ))
    simp only [show 2 - 1 = 1 by decide, Finset.sum_const, nsmul_eq_mul, mul_one] at hsw
    rw [← hsw]
    refine Finset.sum_congr rfl fun L hL => ?_
    exact_mod_cast M.slice_bot_one_card_of_isSimple hS L ((M.mem_slice_iff).mp hL).1
  rw [Finset.sum_sub_distrib, hf13, hf12]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### 2. Coloop Structural Formulas (Base Case for `γ₂ = 0` and Section 5.1) -/

/-- If `e` is a coloop of a simple rank-4 matroid `M` (i.e., `M.rk {e}ᶜ < 4`), then
`M.rk {e}ᶜ = 3`, `z₁(M) = w + 1`, `z₂(M) = 2 w`, and `γ₂(M) = 0`, where
`w = (M.slice ∅ {e}ᶜ 2).card`. -/
lemma coloop_rank4_formulas (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    {e : α} (hcol : M.rk ({e}ᶜ : Finset α) < 4) :
    let H₀ : Finset α := {e}ᶜ
    let w : ℤ := ((M.slice M.botFlat H₀ 2).card : ℤ)
    M.IsFlat H₀ ∧ M.rk H₀ = 3 ∧
    M.zPoly.coeff 1 = w + 1 ∧
    M.zPoly.coeff 2 = 2 * w ∧
    M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 = 0 := by
  intro H₀ w
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have he_rk : M.rk {e} = 1 := M.rk_singleton_of_isSimple hS e
  have hH0_union : insert e H₀ = Finset.univ := by
    ext x; simp only [H₀, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact em (x = e)
  have hH0_rk : M.rk H₀ = 3 := by
    have h1 := M.rk_insert_le_add_one H₀ e
    rw [hH0_union] at h1
    change M.rank ≤ M.rk H₀ + 1 at h1
    dsimp only [H₀] at h1 ⊢
    omega
  have hH0_flat : M.IsFlat H₀ := by
    intro x hx
    have hxe : x = e := by
      simp only [H₀, Finset.mem_compl, Finset.mem_singleton, not_not] at hx
      exact hx
    subst hxe
    rw [hH0_union]
    change M.rk H₀ < M.rank
    omega
  -- Rank additivity across the coloop: for every `A ⊆ H₀`, `M.rk (insert e A) = M.rk A + 1`.
  have hrk_add_e : ∀ A : Finset α, A ⊆ H₀ → M.rk (insert e A) = M.rk A + 1 := by
    intro A hAH
    have hle := M.rk_insert_le_add_one A e
    have hsub := M.rk_submod (insert e A) H₀
    have hunion : insert e A ∪ H₀ = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, H₀, Finset.mem_compl,
        Finset.mem_singleton, Finset.mem_univ, iff_true]
      by_cases hxe : x = e
      · exact Or.inl (Or.inl hxe)
      · exact Or.inr hxe
    have hinter : insert e A ∩ H₀ = A := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, H₀, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxA, hne⟩
        · exact (hne rfl).elim
        · exact hxA
      · intro hxA
        have hne : x ≠ e := by
          have := hAH hxA; simp [H₀] at this; exact this
        exact ⟨Or.inr hxA, hne⟩
    rw [hunion, hinter] at hsub
    change M.rank + M.rk A ≤ M.rk (insert e A) + M.rk H₀ at hsub
    omega
  -- Characterization of flats containing `e` vs not containing `e`.
  have hflat_with_e : ∀ F : Finset α, e ∈ F → (M.IsFlat F ↔ M.IsFlat (F.erase e)) := by
    intro F heF
    have hsubH : F.erase e ⊆ H₀ := fun x hx => by
      simp only [H₀, Finset.mem_compl, Finset.mem_singleton]
      exact (Finset.mem_erase.mp hx).1
    have hF_eq : insert e (F.erase e) = F := Finset.insert_erase heF
    constructor
    · intro hF x hx
      by_cases hxe : x = e
      · subst hxe
        have h1 := hrk_add_e (F.erase x) hsubH
        rw [hF_eq] at h1 ⊢
        omega
      · have hxF : x ∉ F := fun hx' => hx (Finset.mem_erase.mpr ⟨hxe, hx'⟩)
        have hlt := hF x hxF
        have hsub2 : insert x (F.erase e) ⊆ H₀ :=
          Finset.insert_subset (by simp [H₀, hxe]) hsubH
        have hins_eq : insert e (insert x (F.erase e)) = insert x F := by
          rw [Finset.insert_comm, hF_eq]
        have h1 := hrk_add_e (F.erase e) hsubH
        have h2 := hrk_add_e (insert x (F.erase e)) hsub2
        rw [hF_eq] at h1; rw [hins_eq] at h2
        omega
    · intro hFe x hxF
      have hxe : x ≠ e := fun h => hxF (h ▸ heF)
      have hxFe : x ∉ F.erase e := fun h => hxF (Finset.erase_subset e F h)
      have hlt := hFe x hxFe
      have hsub2 : insert x (F.erase e) ⊆ H₀ :=
        Finset.insert_subset (by simp [H₀, hxe]) hsubH
      have hins_eq : insert e (insert x (F.erase e)) = insert x F := by
        rw [Finset.insert_comm, hF_eq]
      have h1 := hrk_add_e (F.erase e) hsubH
      have h2 := hrk_add_e (insert x (F.erase e)) hsub2
      rw [hF_eq] at h1; rw [hins_eq] at h2
      omega
  -- Partition `L₃` into `{H₀}` and `{insert e L | L ∈ slice ∅ H₀ 2}`.
  have hL3_eq : M.slice M.botFlat Finset.univ 3 =
      insert H₀ ((M.slice M.botFlat H₀ 2).image (insert e)) := by
    ext H
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.mem_insert, Finset.mem_image,
      Finset.subset_univ, true_and, Finset.empty_subset]
    constructor
    · rintro ⟨hH, hrk⟩
      by_cases heH : e ∈ H
      · right
        have hsubH : H.erase e ⊆ H₀ := fun x hx => by
          simp only [H₀, Finset.mem_compl, Finset.mem_singleton]
          exact (Finset.mem_erase.mp hx).1
        have h1 := hrk_add_e (H.erase e) hsubH
        rw [Finset.insert_erase heH] at h1
        exact ⟨H.erase e, ⟨(hflat_with_e H heH).mp hH, hsubH, by omega⟩, Finset.insert_erase heH⟩
      · left
        have hsubH : H ⊆ H₀ := fun x hx => by
          simp only [H₀, Finset.mem_compl, Finset.mem_singleton]
          exact fun h => heH (h ▸ hx)
        exact M.eq_of_subset_of_rk_eq hH hsubH (by omega)
    · rintro (rfl | ⟨L, ⟨hL, hLH, hrkL⟩, rfl⟩)
      · exact ⟨hH0_flat, hH0_rk⟩
      · have heL : e ∉ L := fun h => by have := hLH h; simp [H₀] at this
        have her : (insert e L).erase e = L := Finset.erase_insert heL
        exact ⟨(hflat_with_e (insert e L) (Finset.mem_insert_self e L)).mpr (by rwa [her]),
          by rw [hrk_add_e L hLH, hrkL]⟩
  -- Partition `L₂` into `slice ∅ H₀ 2` and `{insert e {x} | x ∈ H₀}`.
  have hL2_eq : M.slice M.botFlat Finset.univ 2 =
      M.slice M.botFlat H₀ 2 ∪ H₀.image (fun x => ({e, x} : Finset α)) := by
    ext L
    simp only [mem_slice_iff, hbot, M.rk_empty, zero_add, Finset.mem_union, Finset.mem_image,
      Finset.subset_univ, true_and, Finset.empty_subset]
    constructor
    · rintro ⟨hL, hrk⟩
      by_cases heL : e ∈ L
      · right
        have hsubH : L.erase e ⊆ H₀ := fun x hx => by
          simp only [H₀, Finset.mem_compl, Finset.mem_singleton]
          exact (Finset.mem_erase.mp hx).1
        have h1 := hrk_add_e (L.erase e) hsubH
        rw [Finset.insert_erase heL] at h1
        have hrk_er : M.rk (L.erase e) = 1 := by omega
        have hne : (L.erase e).Nonempty := Finset.card_pos.mp
          (lt_of_lt_of_le Nat.zero_lt_one (hrk_er ▸ M.rk_le_card _))
        obtain ⟨x, hx⟩ := hne
        have heq_er : L.erase e = {x} := (M.eq_of_subset_of_rk_eq
          (M.isFlat_singleton_of_isSimple hS x) (Finset.singleton_subset_iff.mpr hx)
          (by rw [M.rk_singleton_of_isSimple hS x, hrk_er])).symm
        refine ⟨x, hsubH hx, ?_⟩
        rw [← Finset.insert_erase heL, heq_er]
      · left
        exact ⟨hL, fun x hx => by simp only [H₀, Finset.mem_compl, Finset.mem_singleton]; exact fun h => heL (h ▸ hx), hrk⟩
    · rintro (⟨hL, _, hrk⟩ | ⟨x, hxH, rfl⟩)
      · exact ⟨hL, hrk⟩
      · have hne : x ≠ e := by simp [H₀] at hxH; exact hxH
        have hsub : ({x} : Finset α) ⊆ H₀ := Finset.singleton_subset_iff.mpr hxH
        have her : ({e, x} : Finset α).erase e = {x} := Finset.erase_insert (by simp [hne.symm])
        refine ⟨(hflat_with_e {e, x} (Finset.mem_insert_self e {x})).mpr
          (by rw [her]; exact M.isFlat_singleton_of_isSimple hS x), ?_⟩
        rw [hrk_add_e {x} hsub, M.rk_singleton_of_isSimple hS x]
  have hH0_notmem : H₀ ∉ (M.slice M.botFlat H₀ 2).image (insert e) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨L, _, heq⟩
    have heH : e ∈ H₀ := heq ▸ Finset.mem_insert_self e L
    simp [H₀] at heH
  have hins_inj : Set.InjOn (insert e) (M.slice M.botFlat H₀ 2 : Set (Finset α)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have he1 : e ∉ L₁ := fun h => by
      have := ((M.mem_slice_iff).mp hL₁).2.2.1 h; simp [H₀] at this
    have he2 : e ∉ L₂ := fun h => by
      have := ((M.mem_slice_iff).mp hL₂).2.2.1 h; simp [H₀] at this
    have := congrArg (fun S => S.erase e) heq
    simpa [Finset.erase_insert he1, Finset.erase_insert he2] using this
  have hpair_inj : Set.InjOn (fun x => ({e, x} : Finset α)) (H₀ : Set α) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ≠ e := by simp [H₀] at hx₁; exact hx₁
    have h2 : x₂ ≠ e := by simp [H₀] at hx₂; exact hx₂
    have := congrArg (fun S => S.erase e) heq
    simp only [Finset.erase_insert (by simp [h1.symm] : e ∉ ({x₁} : Finset α)),
      Finset.erase_insert (by simp [h2.symm] : e ∉ ({x₂} : Finset α))] at this
    exact Finset.singleton_injective this
  have hL2_disj : Disjoint (M.slice M.botFlat H₀ 2) (H₀.image (fun x => ({e, x} : Finset α))) := by
    refine Finset.disjoint_left.mpr fun L hL1 hL2 => ?_
    rcases Finset.mem_image.mp hL2 with ⟨x, _, rfl⟩
    have heH : e ∈ H₀ := ((M.mem_slice_iff).mp hL1).2.2.1 (Finset.mem_insert_self e {x})
    simp [H₀] at heH
  have hz1_eq : M.zPoly.coeff 1 = w + 1 := by
    rw [M.zPoly_coeff_one (by omega), hr, show 4 - 1 = 3 by decide, hL3_eq,
      Finset.card_insert_of_notMem hH0_notmem, Finset.card_image_of_injOn hins_inj]
    push_cast; ring
  have hgamma0 : M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 = 0 := by
    rw [M.gamma2_formula_of_isSimple hS hr, hL3_eq, hL2_eq,
      Finset.sum_insert hH0_notmem, Finset.sum_image hins_inj,
      Finset.sum_union hL2_disj, Finset.sum_image hpair_inj]
    have hsum_ins : ∑ L ∈ M.slice M.botFlat H₀ 2, (((insert e L).card : ℤ) - 2) =
        ∑ L ∈ M.slice M.botFlat H₀ 2, ((L.card : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun L hL => ?_
      have heL : e ∉ L := fun h => by
        have := ((M.mem_slice_iff).mp hL).2.2.1 h; simp [H₀] at this
      rw [Finset.card_insert_of_notMem heL]; push_cast; ring
    have hsum_pair : ∑ x ∈ H₀, ((({e, x} : Finset α).card : ℤ) - 1) = (H₀.card : ℤ) := by
      calc ∑ x ∈ H₀, ((({e, x} : Finset α).card : ℤ) - 1)
            = ∑ _x ∈ H₀, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hne : e ≠ x := by simp [H₀] at hx; exact Ne.symm hx
              rw [Finset.card_pair hne]; norm_num
        _ = (H₀.card : ℤ) := by simp
    rw [hsum_ins, hsum_pair]
    ring
  have hz2_eq : M.zPoly.coeff 2 = 2 * w := by linarith
  exact ⟨hH0_flat, hH0_rk, hz1_eq, hz2_eq, hgamma0⟩

/-! ### 3. Single-Element Deletion & Elementary Proof of `γ₂(M) ≥ 0` -/

/-- Deletion `M \ e` on the subtype `{x : α // x ≠ e}`. -/
def deleteElem (M : FinMatroid α) (e : α) : FinMatroid {x : α // x ≠ e} where
  rk S := M.rk (S.image Subtype.val)
  rk_le_card S := by
    have := M.rk_le_card (S.image Subtype.val)
    rwa [Finset.card_image_of_injective S Subtype.val_injective] at this
  rk_mono _ _ hAB := M.rk_mono (Finset.image_subset_image hAB)
  rk_submod A B := by
    rw [Finset.image_union, Finset.image_inter A B Subtype.val_injective]
    exact M.rk_submod _ _

private lemma deleteElem_isSimple (M : FinMatroid α) (hS : M.IsSimple) (e : α) :
    (M.deleteElem e).IsSimple := by
  intro S hScard
  change M.rk (S.image Subtype.val) = S.card
  rw [hS (S.image Subtype.val) (by rwa [Finset.card_image_of_injective _ Subtype.val_injective]),
    Finset.card_image_of_injective _ Subtype.val_injective]

private lemma deleteElem_rank_of_not_coloop (M : FinMatroid α) {e : α}
    (hnc : M.rk ({e}ᶜ : Finset α) = M.rank) :
    (M.deleteElem e).rank = M.rank := by
  change M.rk ((Finset.univ : Finset {x : α // x ≠ e}).image Subtype.val) = M.rank
  have heq : (Finset.univ : Finset {x : α // x ≠ e}).image Subtype.val = {e}ᶜ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [heq, hnc]

private lemma gamma2_nonneg_of_isSimple_aux :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      Fintype.card α = n → M.IsSimple → M.rank = 4 →
      0 ≤ M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ M hcard hS hr
    by_cases hcol : ∃ e : α, M.rk ({e}ᶜ : Finset α) < 4
    · rcases hcol with ⟨e, he⟩
      rw [(M.coloop_rank4_formulas hS hr he).2.2.2.2]
    · push Not at hcol
      have hpos : 0 < Fintype.card α := by
        have := M.rk_le_card Finset.univ
        change M.rank ≤ Fintype.card α at this; omega
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp hpos
      have hnc : M.rk ({e}ᶜ : Finset α) = M.rank := by
        have hle : M.rk ({e}ᶜ : Finset α) ≤ M.rank := M.rk_mono (Finset.subset_univ _)
        have hge := hcol e
        omega
      let M' := M.deleteElem e
      have hS' : M'.IsSimple := M.deleteElem_isSimple hS e
      have hr' : M'.rank = 4 := by rw [M.deleteElem_rank_of_not_coloop hnc, hr]
      have hcard' : Fintype.card {x : α // x ≠ e} < n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq e]
        omega
      have hIH : 0 ≤ M'.zPoly.coeff 2 - 2 * M'.zPoly.coeff 1 + 2 :=
        ih (Fintype.card {x : α // x ≠ e}) hcard' M' rfl hS' hr'
      rw [M.gamma2_formula_of_isSimple hS hr]
      rw [M'.gamma2_formula_of_isSimple hS' hr'] at hIH
      have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
      have hbot' : M'.botFlat = ∅ := M'.botFlat_eq_empty_of_isSimple hS'
      -- Map surviving rank-`k` flats of `M` bijectively onto rank-`k` flats of `M'`.
      let dropE (F : Finset α) : Finset {x : α // x ≠ e} :=
        Finset.univ.filter (fun y : {x : α // x ≠ e} => y.1 ∈ F)
      have hdrop_img : ∀ F : Finset α, (dropE F).image Subtype.val = F.erase e := by
        intro F; ext x
        simp only [dropE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨y, hyF, hyx⟩ => ⟨hyx ▸ y.2, hyx ▸ hyF⟩, fun ⟨hne, hxF⟩ => ⟨⟨x, hne⟩, hxF, rfl⟩⟩
      have hdrop_card : ∀ F : Finset α, (dropE F).card = (F.erase e).card := fun F => by
        rw [← Finset.card_image_of_injective (dropE F) Subtype.val_injective, hdrop_img F]
      have hsurv_bij : ∀ (k : ℕ),
          ((M.slice M.botFlat Finset.univ k).filter (fun F => M.rk (F.erase e) = k)).image dropE =
            M'.slice M'.botFlat Finset.univ k := by
        intro k
        ext S
        simp only [Finset.mem_image, Finset.mem_filter, mem_slice_iff, hbot, hbot',
          M.rk_empty, M'.rk_empty, zero_add, Finset.subset_univ, true_and, Finset.empty_subset]
        constructor
        · rintro ⟨F, ⟨⟨hF, _⟩, hrk_er⟩, rfl⟩
          refine ⟨fun y hyS => ?_, ?_⟩
          · change M.rk ((dropE F).image Subtype.val) < M.rk ((insert y (dropE F)).image Subtype.val)
            rw [Finset.image_insert, hdrop_img F, hrk_er]
            have hyF : y.1 ∉ F := fun h => hyS (by simp [dropE, h])
            have hcl : M.cl (F.erase e) = F :=
              M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
                (M.cl_subset_of_isFlat hF (Finset.erase_subset e F))
                (by rw [M.rk_cl, hrk_er, ‹M.rk F = k›])
            have hycl : y.1 ∉ M.cl (F.erase e) := hcl.symm ▸ hyF
            have hne := (M.mem_cl_iff).not.mp hycl
            have hle := M.rk_mono (Finset.subset_insert y.1 (F.erase e))
            omega
          · change M.rk ((dropE F).image Subtype.val) = k
            rw [hdrop_img F, hrk_er]
        · rintro ⟨hSflat, hrkS⟩
          change M.rk (S.image Subtype.val) = k at hrkS
          let F := M.cl (S.image Subtype.val)
          have hdropF : dropE F = S := by
            ext y
            simp only [dropE, Finset.mem_filter, Finset.mem_univ, true_and, F, M.mem_cl_iff]
            constructor
            · intro hrk_ins
              by_contra hyS
              have hlt := hSflat y hyS
              change M.rk (S.image Subtype.val) < M.rk ((insert y S).image Subtype.val) at hlt
              rw [Finset.image_insert] at hlt
              omega
            · intro hyS
              rw [Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨y, hyS, rfl⟩)]
          have hFer : F.erase e = S.image Subtype.val := by
            rw [← hdrop_img F, hdropF]
          exact ⟨F, ⟨⟨M.isFlat_cl _, by rw [M.rk_cl, hrkS]⟩, by rw [hFer, hrkS]⟩, hdropF⟩
      have hsurv_inj : ∀ (k : ℕ),
          Set.InjOn dropE (((M.slice M.botFlat Finset.univ k).filter
            (fun F => M.rk (F.erase e) = k)) : Set (Finset α)) := by
        intro k F₁ hF₁ F₂ hF₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, mem_slice_iff, M.rk_botFlat, zero_add] at hF₁ hF₂
        have her : F₁.erase e = F₂.erase e := by
          rw [← hdrop_img F₁, ← hdrop_img F₂, heq]
        have hcl1 : M.cl (F₁.erase e) = F₁ :=
          M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hF₁.1.1 (Finset.erase_subset e F₁))
            (by rw [M.rk_cl, hF₁.2, hF₁.1.2.2.2])
        have hcl2 : M.cl (F₂.erase e) = F₂ :=
          M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hF₂.1.1 (Finset.erase_subset e F₂))
            (by rw [M.rk_cl, hF₂.2, hF₂.1.2.2.2])
        rw [← hcl1, ← hcl2, her]
      -- Compute exact line-sum drop `= (M.slice {e} Finset.univ 1).card`.
      have hL2_drop :
          (∑ L ∈ M.slice M.botFlat Finset.univ 2, ((L.card : ℤ) - 1)) -
            (∑ L' ∈ M'.slice M'.botFlat Finset.univ 2, ((L'.card : ℤ) - 1)) =
          ((M.slice {e} Finset.univ 1).card : ℤ) := by
        rw [← hsurv_bij 2, Finset.sum_image (hsurv_inj 2)]
        rw [← Finset.sum_filter_add_sum_filter_not (M.slice M.botFlat Finset.univ 2)
          (fun F => M.rk (F.erase e) = 2)]
        have hsurv_diff :
            (∑ L ∈ (M.slice M.botFlat Finset.univ 2).filter (fun F => M.rk (F.erase e) = 2),
                ((L.card : ℤ) - 1)) -
              (∑ L ∈ (M.slice M.botFlat Finset.univ 2).filter (fun F => M.rk (F.erase e) = 2),
                (((dropE L).card : ℤ) - 1)) =
              ∑ L ∈ (M.slice M.botFlat Finset.univ 2).filter (fun F => M.rk (F.erase e) = 2),
                if e ∈ L then (1 : ℤ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [hdrop_card L]
          by_cases heL : e ∈ L
          · have hposL : 1 ≤ L.card := Finset.card_pos.mpr ⟨e, heL⟩
            rw [Finset.card_erase_of_mem heL]
            simp only [heL, ↓reduceIte]; omega
          · rw [Finset.erase_eq_of_notMem heL]; simp [heL]
        have hkill_diff :
            ∑ L ∈ (M.slice M.botFlat Finset.univ 2).filter (fun F => ¬ M.rk (F.erase e) = 2),
                ((L.card : ℤ) - 1) =
              ∑ L ∈ (M.slice M.botFlat Finset.univ 2).filter (fun F => ¬ M.rk (F.erase e) = 2),
                if e ∈ L then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          simp only [Finset.mem_filter, mem_slice_iff, M.rk_botFlat, zero_add] at hL
          have heL : e ∈ L := by
            by_contra hnot
            rw [Finset.erase_eq_of_notMem hnot] at hL
            exact hL.2 hL.1.2.2.2
          have hcard2 : L.card = 2 := by
            have hge2 : 2 ≤ L.card := hL.1.2.2.2 ▸ M.rk_le_card L
            by_contra hne2
            have hge3 : 3 ≤ L.card := by omega
            have her2 : 2 ≤ (L.erase e).card := by rw [Finset.card_erase_of_mem heL]; omega
            obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq her2
            have hSrk : M.rk S = 2 := hS S (by omega) ▸ hScard
            have hle1 : 2 ≤ M.rk (L.erase e) := hSrk ▸ M.rk_mono hSsub
            have hle2 : M.rk (L.erase e) ≤ 2 := hL.1.2.2.2 ▸ M.rk_mono (Finset.erase_subset e L)
            exact hL.2 (by omega)
          simp only [heL, ↓reduceIte, hcard2]; norm_num
        have htotal :
            (∑ L ∈ M.slice M.botFlat Finset.univ 2, if e ∈ L then (1 : ℤ) else 0) =
              ((M.slice {e} Finset.univ 1).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext L
          simp only [Finset.mem_filter, mem_slice_iff, hbot, M.rk_empty, zero_add,
            Finset.empty_subset, Finset.subset_univ, true_and, M.rk_singleton_of_isSimple hS e,
            Finset.singleton_subset_iff]
          constructor
          · rintro ⟨⟨hL, hrk⟩, heL⟩; exact ⟨hL, heL, by omega⟩
          · rintro ⟨hL, heL, hrk⟩; exact ⟨⟨hL, by omega⟩, heL⟩
        rw [← Finset.sum_filter_add_sum_filter_not (M.slice M.botFlat Finset.univ 2)
          (fun F => M.rk (F.erase e) = 2) (fun L => if e ∈ L then (1 : ℤ) else 0)] at htotal
        linarith
      -- Lower-bound hyperplane-sum drop `≥ (M.slice {e} Finset.univ 2).card`.
      have hL3_drop :
          ((M.slice {e} Finset.univ 2).card : ℤ) ≤
            (∑ H ∈ M.slice M.botFlat Finset.univ 3, ((H.card : ℤ) - 2)) -
              (∑ H' ∈ M'.slice M'.botFlat Finset.univ 3, ((H'.card : ℤ) - 2)) := by
        rw [← hsurv_bij 3, Finset.sum_image (hsurv_inj 3)]
        rw [← Finset.sum_filter_add_sum_filter_not (M.slice M.botFlat Finset.univ 3)
          (fun F => M.rk (F.erase e) = 3)]
        have hsurv_diff :
            (∑ H ∈ (M.slice M.botFlat Finset.univ 3).filter (fun F => M.rk (F.erase e) = 3),
                ((H.card : ℤ) - 2)) -
              (∑ H ∈ (M.slice M.botFlat Finset.univ 3).filter (fun F => M.rk (F.erase e) = 3),
                (((dropE H).card : ℤ) - 2)) =
              ∑ H ∈ (M.slice M.botFlat Finset.univ 3).filter (fun F => M.rk (F.erase e) = 3),
                if e ∈ H then (1 : ℤ) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun H _ => ?_
          rw [hdrop_card H]
          by_cases heH : e ∈ H
          · have hposH : 1 ≤ H.card := Finset.card_pos.mpr ⟨e, heH⟩
            rw [Finset.card_erase_of_mem heH]
            simp only [heH, ↓reduceIte]; omega
          · rw [Finset.erase_eq_of_notMem heH]; simp [heH]
        have hkill_ge :
            (∑ H ∈ (M.slice M.botFlat Finset.univ 3).filter (fun F => ¬ M.rk (F.erase e) = 3),
                if e ∈ H then (1 : ℤ) else 0) ≤
              ∑ H ∈ (M.slice M.botFlat Finset.univ 3).filter (fun F => ¬ M.rk (F.erase e) = 3),
                ((H.card : ℤ) - 2) := by
          refine Finset.sum_le_sum fun H hH => ?_
          simp only [Finset.mem_filter, mem_slice_iff, M.rk_botFlat, zero_add] at hH
          have hge3 : 3 ≤ H.card := hH.1.2.2.2 ▸ M.rk_le_card H
          split_ifs <;> omega
        have htotal :
            (∑ H ∈ M.slice M.botFlat Finset.univ 3, if e ∈ H then (1 : ℤ) else 0) =
              ((M.slice {e} Finset.univ 2).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext H
          simp only [Finset.mem_filter, mem_slice_iff, hbot, M.rk_empty, zero_add,
            Finset.empty_subset, Finset.subset_univ, true_and, M.rk_singleton_of_isSimple hS e,
            Finset.singleton_subset_iff]
          constructor
          · rintro ⟨⟨hH, hrk⟩, heH⟩; exact ⟨hH, heH, by omega⟩
          · rintro ⟨hH, heH, hrk⟩; exact ⟨⟨hH, by omega⟩, heH⟩
        rw [← Finset.sum_filter_add_sum_filter_not (M.slice M.botFlat Finset.univ 3)
          (fun F => M.rk (F.erase e) = 3) (fun H => if e ∈ H then (1 : ℤ) else 0)] at htotal
        linarith
      -- Apply rank-3 top-heavy (`W₁(M/e) ≤ W₂(M/e)`) via `rank3_points_le_lines`!
      have htop : (M.slice {e} Finset.univ 1).card ≤ (M.slice {e} Finset.univ 2).card :=
        M.rank3_points_le_lines (M.isFlat_singleton_of_isSimple hS e)
          (by rw [hr, M.rk_singleton_of_isSimple hS e])
      have htop_z : ((M.slice {e} Finset.univ 1).card : ℤ) ≤ ((M.slice {e} Finset.univ 2).card : ℤ) := by
        exact_mod_cast htop
      linarith

/-- **Proposition 3.2 (`γ₂(M) ≥ 0` for all rank-4 matroids, simple or non-simple):** -/
theorem zPoly_rank4_gamma2_nonneg_proof (M : FinMatroid α) (hr : M.rank = 4) :
    0 ≤ M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 := by
  rw [← M.simplify_zPoly]
  exact gamma2_nonneg_of_isSimple_aux (Fintype.card _) M.simplify rfl M.simplify_isSimple
    (by rw [M.simplify_rank, hr])

end ZmRank5RealRoots.FinMatroid
