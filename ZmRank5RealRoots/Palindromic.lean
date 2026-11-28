module

public import ZmRank5RealRoots.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Lattice-of-Flats Machinery, Closure Operator, and `Z`-Polynomial Palindromicity

Proves directly from `ZmRank5RealRoots.Defs` (identical to `Challenge.lean`) for **arbitrary** finite
matroids `M : FinMatroid α` (no simplicity or looplessness assumption needed):
1. Basic lattice-of-flats, `botFlat`, closure operator `cl`, rank slices, and double-counting.
2. Incidence-algebra Möbius inversion (`mu_sum_right`, `mu_sum_left`).
3. Kazhdan–Lusztig palindromicity (`klPoly_rev_eq_sum`) and Proudfoot–Xu–Young (2018)
   `Z`-polynomial palindromicity (`zPoly_rev_eq_self`: `z_k = z_{r - k}`).
4. Closed forms for `klPoly` at ranks `1, 2, 3` and universal formulas for `z_0, z_1, z_2`.
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace ZmRank5RealRoots.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Basic Lattice-of-Flats, `botFlat`, and Closure Operator `cl` -/

lemma rk_empty (M : FinMatroid α) : M.rk ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using M.rk_le_card ∅)

lemma rk_insert_le_add_one (M : FinMatroid α) (A : Finset α) (x : α) :
    M.rk (insert x A) ≤ M.rk A + 1 := by
  have hsub := M.rk_submod {x} A
  have hcard : M.rk {x} ≤ 1 := by simpa using M.rk_le_card {x}
  have hunion : ({x} : Finset α) ∪ A = insert x A := Finset.singleton_union x A
  rw [hunion] at hsub
  omega

lemma rk_lt_of_ssubset (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊂ G) : M.rk F < M.rk G := by
  obtain ⟨x, hxG, hxF⟩ := Finset.exists_of_ssubset hFG
  exact lt_of_lt_of_le (hF x hxF) (M.rk_mono (Finset.insert_subset hxG hFG.subset))

lemma eq_of_subset_of_rk_eq (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hrk : M.rk F = M.rk G) : F = G := by
  by_contra hne
  have hlt := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hne⟩)
  omega

lemma isFlat_univ (M : FinMatroid α) : M.IsFlat Finset.univ :=
  fun x hx => (hx (Finset.mem_univ x)).elim

lemma rk_eq_zero_of_subset_botFlat (M : FinMatroid α) :
    ∀ S : Finset α, S ⊆ M.botFlat → M.rk S = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact M.rk_empty
  | @insert x S hx ih =>
    intro hsub
    have hx0 : M.rk {x} = 0 := by
      have hxmem : x ∈ M.botFlat := hsub (Finset.mem_insert_self x S)
      simpa [botFlat] using hxmem
    have hS0 : M.rk S = 0 := ih (Finset.Subset.trans (Finset.subset_insert x S) hsub)
    have hsubmod := M.rk_submod {x} S
    rw [Finset.singleton_union] at hsubmod
    omega

lemma rk_botFlat (M : FinMatroid α) : M.rk M.botFlat = 0 :=
  M.rk_eq_zero_of_subset_botFlat M.botFlat Finset.Subset.rfl

lemma isFlat_botFlat (M : FinMatroid α) : M.IsFlat M.botFlat := by
  classical
  intro x hx
  rw [M.rk_botFlat]
  have hxne : M.rk {x} ≠ 0 := by
    intro h0
    exact hx (by simp [botFlat, h0])
  have hle : M.rk {x} ≤ M.rk (insert x M.botFlat) :=
    M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x M.botFlat))
  omega

lemma botFlat_subset_of_isFlat (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.botFlat ⊆ F := by
  classical
  intro x hx
  by_contra hxF
  have hx0 : M.rk {x} = 0 := by simpa [botFlat] using hx
  have hsub := M.rk_submod {x} F
  rw [Finset.singleton_union] at hsub
  have hlt := hF x hxF
  omega

lemma botFlat_eq_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.botFlat = ∅ := by
  classical
  ext x
  simp only [botFlat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have h1 : M.rk {x} = 1 := by simpa using hS {x} (by simp)
  omega

lemma isFlat_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.IsFlat ∅ := by
  rw [← M.botFlat_eq_empty_of_isSimple hS]
  exact M.isFlat_botFlat

lemma mem_flats_iff (M : FinMatroid α) {H : Finset α} :
    H ∈ M.flats ↔ M.IsFlat H := by
  classical
  simp [flats]

lemma mem_interval_iff (M : FinMatroid α) {F G H : Finset α} :
    H ∈ M.interval F G ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G := by
  simp [interval, mem_flats_iff]

/-- Closure operator `cl(A) = {x : rk(insert x A) = rk(A)}`. -/
noncomputable def cl (M : FinMatroid α) (A : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk (insert x A) = M.rk A)

lemma mem_cl_iff (M : FinMatroid α) {A : Finset α} {x : α} :
    x ∈ M.cl A ↔ M.rk (insert x A) = M.rk A := by
  classical
  simp [cl]

lemma subset_cl (M : FinMatroid α) (A : Finset α) : A ⊆ M.cl A := by
  intro x hx
  rw [M.mem_cl_iff, Finset.insert_eq_of_mem hx]

private lemma rk_union_eq_of_subset_cl (M : FinMatroid α) (A : Finset α) :
    ∀ S : Finset α, S ⊆ M.cl A → M.rk (S ∪ A) = M.rk A := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert x S hx ih =>
    intro hsub
    have hxcl : M.rk (insert x A) = M.rk A :=
      (M.mem_cl_iff).mp (hsub (Finset.mem_insert_self x S))
    have hSA : M.rk (S ∪ A) = M.rk A :=
      ih (Finset.Subset.trans (Finset.subset_insert x S) hsub)
    have hge : M.rk A ≤ M.rk (insert x S ∪ A) := M.rk_mono Finset.subset_union_right
    have hsubmod := M.rk_submod (insert x A) (S ∪ A)
    have hunion : insert x A ∪ (S ∪ A) = insert x S ∪ A := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h => by rcases h with (rfl | hA) | (hS | hA) <;> simp [*],
        fun h => by rcases h with (rfl | hS) | hA <;> simp [*]⟩
    have hinter : A ⊆ insert x A ∩ (S ∪ A) := by
      intro y hy; simp [hy]
    have hle_inter : M.rk A ≤ M.rk (insert x A ∩ (S ∪ A)) := M.rk_mono hinter
    rw [hunion, hxcl, hSA] at hsubmod
    omega

lemma rk_cl (M : FinMatroid α) (A : Finset α) : M.rk (M.cl A) = M.rk A := by
  have h := M.rk_union_eq_of_subset_cl A (M.cl A) Finset.Subset.rfl
  rwa [Finset.union_eq_left.mpr (M.subset_cl A)] at h

lemma isFlat_cl (M : FinMatroid α) (A : Finset α) : M.IsFlat (M.cl A) := by
  intro x hx
  rw [M.rk_cl]
  have hne : M.rk (insert x A) ≠ M.rk A := by
    intro heq
    exact hx ((M.mem_cl_iff).mpr heq)
  have h1 : M.rk A ≤ M.rk (insert x A) := M.rk_mono (Finset.subset_insert x A)
  have h2 : M.rk (insert x A) ≤ M.rk (insert x (M.cl A)) :=
    M.rk_mono (Finset.insert_subset_insert x (M.subset_cl A))
  omega

lemma cl_subset_of_isFlat (M : FinMatroid α) {A F : Finset α}
    (hF : M.IsFlat F) (hAF : A ⊆ F) : M.cl A ⊆ F := by
  intro x hx
  by_contra hxF
  have hxcl : M.rk (insert x A) = M.rk A := (M.mem_cl_iff).mp hx
  have hsub := M.rk_submod (insert x A) F
  have hunion : insert x A ∪ F = insert x F := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hyA) | hyF)
      · exact Or.inl rfl
      · exact Or.inr (hAF hyA)
      · exact Or.inr hyF
    · rintro (rfl | hyF)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hyF
  have hinter : A ⊆ insert x A ∩ F := by
    intro y hy; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hy, hAF hy⟩
  have hle_inter : M.rk A ≤ M.rk (insert x A ∩ F) := M.rk_mono hinter
  have hlt := hF x hxF
  rw [hunion, hxcl] at hsub
  omega

lemma isFlat_inter (M : FinMatroid α) {F₁ F₂ : Finset α}
    (h₁ : M.IsFlat F₁) (h₂ : M.IsFlat F₂) : M.IsFlat (F₁ ∩ F₂) := by
  intro x hx
  by_contra hle
  have hle' : M.rk (insert x (F₁ ∩ F₂)) ≤ M.rk (F₁ ∩ F₂) := Nat.le_of_not_lt hle
  have hge : M.rk (F₁ ∩ F₂) ≤ M.rk (insert x (F₁ ∩ F₂)) := M.rk_mono (Finset.subset_insert x _)
  have hcl : x ∈ M.cl (F₁ ∩ F₂) := (M.mem_cl_iff).mpr (Nat.le_antisymm hle' hge)
  have h1 : x ∈ F₁ := M.cl_subset_of_isFlat h₁ Finset.inter_subset_left hcl
  have h2 : x ∈ F₂ := M.cl_subset_of_isFlat h₂ Finset.inter_subset_right hcl
  exact hx (Finset.mem_inter.mpr ⟨h1, h2⟩)

lemma rk_cl_insert_eq_succ (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) {x : α} (hx : x ∉ F) :
    M.rk (M.cl (insert x F)) = M.rk F + 1 := by
  rw [M.rk_cl]
  have hlt := hF x hx
  have hle := M.rk_insert_le_add_one F x
  omega

/-! ### 2. Unfolding Lemmas for `mu`, `charPoly`, `lowTrunc`, `klPoly` -/

lemma mu_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.mu F F = 1 := by
  rw [mu]
  simp [hF]

lemma mu_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.mu F G = - ∑ H ∈ (M.interval F G).erase G, M.mu F H := by
  rw [mu]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 1
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hHG : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩
  have h1 : M.rk F ≤ M.rk H := M.rk_mono hH.2.2.1
  have h2 : M.rk H < M.rk G := M.rk_lt_of_ssubset hH.2.1 hHG
  have hlt : M.rk H - M.rk F < M.rk G - M.rk F := by omega
  simp [hlt]

lemma coeff_lowTrunc (n : ℕ) (p : ℤ[X]) (k : ℕ) :
    (lowTrunc n p).coeff k = if k < n then p.coeff k else 0 := by
  unfold lowTrunc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · simp [hk]
  · rw [ite_eq_right_iff.mpr (fun h => (hk h).elim)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b < n := Finset.mem_range.mp hb
    have hkb : k ≠ b := by omega
    simp [hkb]

lemma klPoly_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.klPoly F F = 1 := by
  rw [klPoly]
  simp [hF]

lemma klPoly_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.klPoly F G =
      - lowTrunc ((M.rk G - M.rk F + 1) / 2)
          (∑ H ∈ (M.interval F G).erase F, M.charPoly F H * M.klPoly H G) := by
  rw [klPoly]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 2
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
  have h1 : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
  have h2 : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
  have hlt : M.rk G - M.rk H < M.rk G - M.rk F := by omega
  simp [hlt]

lemma charPoly_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.charPoly F F = 1 := by
  unfold charPoly
  have hint : M.interval F F = {F} := by
    ext H
    simp only [mem_interval_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
      fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
  rw [hint, Finset.sum_singleton, M.mu_self hF, Nat.sub_self]
  simp

lemma charPoly_coeff (M : FinMatroid α) (F G : Finset α) (k : ℕ) :
    (M.charPoly F G).coeff k =
      ∑ H ∈ M.interval F G, if M.rk G - M.rk H = k then M.mu F H else 0 := by
  unfold charPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : M.rk G - M.rk H = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-! ### 3. Rank Slices, Existence of Intermediate Flats, and Double Counting -/

/-- Flats in `[F, G]` of relative rank `k` (`rk H = rk F + k`). -/
noncomputable def slice (M : FinMatroid α) (F G : Finset α) (k : ℕ) : Finset (Finset α) :=
  (M.interval F G).filter (fun H => M.rk H = M.rk F + k)

lemma mem_slice_iff (M : FinMatroid α) {F G H : Finset α} {k : ℕ} :
    H ∈ M.slice F G k ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G ∧ M.rk H = M.rk F + k := by
  simp [slice, mem_interval_iff, and_assoc]

lemma slice_zero (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) :
    M.slice F G 0 = {F} := by
  ext H
  simp only [mem_slice_iff, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hFH, _, hrk⟩
    exact (M.eq_of_subset_of_rk_eq hF hFH hrk.symm).symm
  · rintro rfl
    exact ⟨hF, Finset.Subset.rfl, hFG, rfl⟩

lemma slice_top (M : FinMatroid α) {F G : Finset α}
    (hG : M.IsFlat G) (hFG : F ⊆ G) :
    M.slice F G (M.rk G - M.rk F) = {G} := by
  ext H
  simp only [mem_slice_iff, Finset.mem_singleton]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  constructor
  · rintro ⟨hH, _, hHG, hrk⟩
    exact M.eq_of_subset_of_rk_eq hH hHG (by omega)
  · rintro rfl
    exact ⟨hG, hFG, Finset.Subset.rfl, by omega⟩

lemma slice_top_of_eq (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) :
    M.slice F G d = {G} :=
  hd ▸ M.slice_top hG hFG

lemma exists_mem_slice (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∀ k : ℕ, k ≤ M.rk G - M.rk F → (M.slice F G k).Nonempty
  | 0, _ => ⟨F, (M.mem_slice_iff).mpr ⟨hF, Finset.Subset.rfl, hFG, by omega⟩⟩
  | k + 1, hk => by
    have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
    obtain ⟨H, hH⟩ := M.exists_mem_slice hF hG hFG k (by omega)
    have hh := (M.mem_slice_iff).mp hH
    have hne : H ≠ G := by intro heq; subst heq; omega
    obtain ⟨x, hxG, hxH⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hh.2.2.1, hne⟩)
    refine ⟨M.cl (insert x H), (M.mem_slice_iff).mpr ⟨M.isFlat_cl _, ?_, ?_, ?_⟩⟩
    · exact hh.2.1.trans ((Finset.subset_insert x H).trans (M.subset_cl _))
    · exact M.cl_subset_of_isFlat hG (Finset.insert_subset hxG hh.2.2.1)
    · rw [M.rk_cl_insert_eq_succ hh.1 hxH, hh.2.2.2]; omega

lemma card_slice_one_ge_two (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : 2 ≤ M.rk G - M.rk F) :
    2 ≤ (M.slice F G 1).card := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  obtain ⟨P₁, hP₁⟩ := M.exists_mem_slice hF hG hFG 1 (by omega)
  have hp1 := (M.mem_slice_iff).mp hP₁
  have hne : P₁ ≠ G := by intro heq; subst heq; omega
  obtain ⟨y, hyG, hyP₁⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hp1.2.2.1, hne⟩)
  have hyF : y ∉ F := fun hy => hyP₁ (hp1.2.1 hy)
  let P₂ := M.cl (insert y F)
  have hP₂ : P₂ ∈ M.slice F G 1 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, (Finset.subset_insert y F).trans (M.subset_cl _),
     M.cl_subset_of_isFlat hG (Finset.insert_subset hyG hFG), M.rk_cl_insert_eq_succ hF hyF⟩
  have hne12 : P₁ ≠ P₂ := by
    intro heq
    have hyP₂ : y ∈ P₂ := M.subset_cl _ (Finset.mem_insert_self y F)
    exact hyP₁ (heq ▸ hyP₂)
  have hsub : ({P₁, P₂} : Finset (Finset α)) ⊆ M.slice F G 1 := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact hP₁
    · rwa [Finset.mem_singleton.mp hP]
  have hcard : ({P₁, P₂} : Finset (Finset α)).card = 2 := Finset.card_pair hne12
  exact hcard ▸ Finset.card_le_card hsub

lemma card_slice_sub_one_ge_two (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : 2 ≤ M.rk G - M.rk F) :
    2 ≤ (M.slice F G (M.rk G - M.rk F - 1)).card := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  obtain ⟨P, hP⟩ := M.exists_mem_slice hF hG hFG (M.rk G - M.rk F - 2) (by omega)
  have hp := (M.mem_slice_iff).mp hP
  have h2 := M.card_slice_one_ge_two hp.1 hG hp.2.2.1 (by omega)
  have hsub : M.slice P G 1 ⊆ M.slice F G (M.rk G - M.rk F - 1) := by
    intro H hH
    have hh := (M.mem_slice_iff).mp hH
    exact (M.mem_slice_iff).mpr ⟨hh.1, hp.2.1.trans hh.2.1, hh.2.2.1, by omega⟩
  exact le_trans h2 (Finset.card_le_card hsub)

lemma card_slice_one_ge_three (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : 3 ≤ M.rk G - M.rk F) :
    3 ≤ (M.slice F G 1).card := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  obtain ⟨H, hH⟩ := M.exists_mem_slice hF hG hFG 2 (by omega)
  have hh := (M.mem_slice_iff).mp hH
  have hcard2 := M.card_slice_one_ge_two hF hh.1 hh.2.1 (by omega)
  have hne : H ≠ G := by intro heq; subst heq; omega
  obtain ⟨z, hzG, hzH⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hh.2.2.1, hne⟩)
  have hzF : z ∉ F := fun hz => hzH (hh.2.1 hz)
  let P₃ := M.cl (insert z F)
  have hP₃ : P₃ ∈ M.slice F G 1 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, (Finset.subset_insert z F).trans (M.subset_cl _),
     M.cl_subset_of_isFlat hG (Finset.insert_subset hzG hFG), M.rk_cl_insert_eq_succ hF hzF⟩
  have hP₃not : P₃ ∉ M.slice F H 1 := by
    intro hmem
    have hzP₃ : z ∈ P₃ := M.subset_cl _ (Finset.mem_insert_self z F)
    exact hzH (((M.mem_slice_iff).mp hmem).2.2.1 hzP₃)
  have hsub : insert P₃ (M.slice F H 1) ⊆ M.slice F G 1 := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact hP₃
    · have hp := (M.mem_slice_iff).mp hP
      exact (M.mem_slice_iff).mpr ⟨hp.1, hp.2.1, hp.2.2.1.trans hh.2.2.1, hp.2.2.2⟩
  have hlt := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hP₃not] at hlt
  omega

lemma sum_interval_eq_sum_slices {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ M.interval F G, g H =
      ∑ k ∈ Finset.range (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := M.interval F G) (t := Finset.range (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [Finset.mem_filter, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨hH, hFH, hHG, hk⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hk⟩
      exact ⟨hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    rw [Finset.mem_range]
    omega

lemma sum_interval_erase_top {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase G, g H =
      ∑ k ∈ Finset.range d, ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase G) (t := Finset.range d)
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hkd : k < d := Finset.mem_range.mp hk
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ G := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.2.1
    have h2 := M.rk_lt_of_ssubset hH.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩)
    rw [Finset.mem_range]
    omega

lemma sum_interval_erase_bot {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase F, g H =
      ∑ k ∈ Finset.Ico 1 (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase F) (t := Finset.Ico 1 (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ F := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩)
    have h2 := M.rk_mono hH.2.2.2
    rw [Finset.mem_Ico]
    omega

lemma sum_slice_swap {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) (F G : Finset α) (a b : ℕ) (hab : a ≤ b)
    (g : Finset α → Finset α → β) :
    ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ := by
  classical
  have hL : ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F G a, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₂
    ext H₁
    simp only [Finset.mem_filter, mem_slice_iff]
    exact ⟨fun ⟨h1, hF1, h12, hr1⟩ => ⟨⟨h1, hF1, h12.trans hH₂.2.2.1, hr1⟩, h12⟩,
      fun ⟨⟨h1, hF1, _, hr1⟩, h12⟩ => ⟨h1, hF1, h12, hr1⟩⟩
  have hR : ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice F G b, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₁ hH₁ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₁
    ext H₂
    simp only [Finset.mem_filter, mem_slice_iff]
    constructor
    · rintro ⟨h2, h12, h2G, hr2⟩
      exact ⟨⟨h2, hH₁.2.1.trans h12, h2G, by omega⟩, h12⟩
    · rintro ⟨⟨h2, _, h2G, hr2⟩, h12⟩
      exact ⟨h2, h12, h2G, by omega⟩
  rw [hL, hR, Finset.sum_comm]

/-! ### 4. Incidence Algebra Palindromicity (`klPoly` and `zPoly`) -/

private lemma mu_sum_right_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      ∑ H ∈ M.interval F G, M.mu F H = if F = G then 1 else 0
  | 0, F, G, hF, _, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    simp [hint, M.mu_self hF]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    have hmem : G ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hG, hFG, Finset.Subset.rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, M.mu_of_lt hF hG hlt]
    simp [hlt.ne]

lemma mu_sum_right (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ H ∈ M.interval F G, M.mu F H = if F = G then 1 else 0 :=
  M.mu_sum_right_aux (M.rk G - M.rk F) hF hG hFG rfl

private lemma mu_sum_left_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      ∑ K ∈ M.interval F G, M.mu K G = if F = G then 1 else 0
  | 0, F, G, hF, _, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    simp [hint, M.mu_self hF]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    have ih : ∀ H ∈ (M.interval F G).erase F,
        ∑ K ∈ M.interval H G, M.mu K G = if H = G then 1 else 0 := by
      intro H hH
      rw [Finset.mem_erase, mem_interval_iff] at hH
      have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
      have hltH : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
      have hleH : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
      exact M.mu_sum_left_aux (M.rk G - M.rk H) hH.2.1 hG hH.2.2.2 rfl
    have hswap :
        ∑ H ∈ M.interval F G, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G =
          ∑ K ∈ M.interval F G, (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G := by
      have hL :
          ∑ H ∈ M.interval F G, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G =
            ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G,
              if H ⊆ K then M.mu F H * M.mu K G else 0 := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [mem_interval_iff] at hH
        ext K
        simp only [Finset.mem_filter, mem_interval_iff]
        exact ⟨fun ⟨hK, hHK, hKG⟩ => ⟨⟨hK, hH.2.1.trans hHK, hKG⟩, hHK⟩,
          fun ⟨⟨hK, _, hKG⟩, hHK⟩ => ⟨hK, hHK, hKG⟩⟩
      have hR :
          ∑ K ∈ M.interval F G, (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G =
            ∑ K ∈ M.interval F G, ∑ H ∈ M.interval F G,
              if H ⊆ K then M.mu F H * M.mu K G else 0 := by
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [mem_interval_iff] at hK
        ext H
        simp only [Finset.mem_filter, mem_interval_iff]
        exact ⟨fun ⟨hH, hFH, hHK⟩ => ⟨⟨hH, hFH, hHK.trans hK.2.2⟩, hHK⟩,
          fun ⟨⟨hH, hFH, _⟩, hHK⟩ => ⟨hH, hFH, hHK⟩⟩
      rw [hL, hR, Finset.sum_comm]
    have hLHS :
        ∑ H ∈ M.interval F G, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G =
          (∑ K ∈ M.interval F G, M.mu K G) + M.mu F G := by
      have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
      rw [← Finset.add_sum_erase _ _ hmemF]
      have hFterm : ∑ K ∈ M.interval F G, M.mu F F * M.mu K G = ∑ K ∈ M.interval F G, M.mu K G := by
        simp [M.mu_self hF]
      have hrest :
          ∑ H ∈ (M.interval F G).erase F, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G = M.mu F G := by
        have h1 : ∀ H ∈ (M.interval F G).erase F,
            ∑ K ∈ M.interval H G, M.mu F H * M.mu K G = if H = G then M.mu F G else 0 := by
          intro H hH
          rw [← Finset.mul_sum, ih H hH]
          split_ifs with heq <;> simp [heq]
        have hmemG : G ∈ (M.interval F G).erase F :=
          Finset.mem_erase.mpr ⟨hlt.ne.symm, (M.mem_interval_iff).mpr ⟨hG, hFG, Finset.Subset.rfl⟩⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        simp only [hmemG, ↓reduceIte]
      rw [hFterm, hrest]
    have hRHS :
        ∑ K ∈ M.interval F G, (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G = M.mu F G := by
      have h1 : ∀ K ∈ M.interval F G,
          (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G = if K = F then M.mu F G else 0 := by
        intro K hK
        rw [mem_interval_iff] at hK
        rw [M.mu_sum_right hF hK.1 hK.2.1]
        by_cases heq : K = F
        · subst heq; simp
        · simp [heq, Ne.symm heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
      simp [hmemF]
    rw [hLHS, hRHS] at hswap
    simp [hlt.ne]
    linarith
termination_by d _ _ _ _ _ _ => d
decreasing_by omega

lemma mu_sum_left (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ K ∈ M.interval F G, M.mu K G = if F = G then 1 else 0 :=
  M.mu_sum_left_aux (M.rk G - M.rk F) hF hG hFG rfl

lemma sum_charPoly_left (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (_hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ H ∈ M.interval F G, M.charPoly H G = Polynomial.X ^ (M.rk G - M.rk F) := by
  unfold charPoly
  have hL :
      ∑ H ∈ M.interval F G, ∑ J ∈ M.interval H G,
          Polynomial.C (M.mu H J) * Polynomial.X ^ (M.rk G - M.rk J) =
        ∑ H ∈ M.interval F G, ∑ J ∈ M.interval F G,
          if H ⊆ J then Polynomial.C (M.mu H J) * Polynomial.X ^ (M.rk G - M.rk J) else 0 := by
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_interval_iff] at hH
    ext J
    simp only [Finset.mem_filter, mem_interval_iff]
    exact ⟨fun ⟨hJ, hHJ, hJG⟩ => ⟨⟨hJ, hH.2.1.trans hHJ, hJG⟩, hHJ⟩,
      fun ⟨⟨hJ, _, hJG⟩, hHJ⟩ => ⟨hJ, hHJ, hJG⟩⟩
  rw [hL, Finset.sum_comm]
  have hR :
      ∀ J ∈ M.interval F G,
        (∑ H ∈ M.interval F G,
            if H ⊆ J then Polynomial.C (M.mu H J) * Polynomial.X ^ (M.rk G - M.rk J) else 0) =
          if J = F then Polynomial.X ^ (M.rk G - M.rk F) else 0 := by
    intro J hJ
    rw [mem_interval_iff] at hJ
    have hfilt : (M.interval F G).filter (· ⊆ J) = M.interval F J := by
      ext H
      simp only [Finset.mem_filter, mem_interval_iff]
      exact ⟨fun ⟨⟨hH, hFH, _⟩, hHJ⟩ => ⟨hH, hFH, hHJ⟩,
        fun ⟨hH, hFH, hHJ⟩ => ⟨⟨hH, hFH, hHJ.trans hJ.2.2⟩, hHJ⟩⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← map_sum,
      M.mu_sum_left hF hJ.1 hJ.2.1]
    by_cases heq : J = F
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  rw [Finset.sum_congr rfl hR, Finset.sum_ite_eq']
  have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
  simp [hmemF]

/-- Reversed polynomial `t^d * p(t^{-1})` for a polynomial `p` supported in degrees `≤ d`. -/
noncomputable def revPoly (d : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - k)) * Polynomial.X ^ k

lemma coeff_revPoly (d : ℕ) (p : ℤ[X]) (k : ℕ) :
    (revPoly d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ d
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hkmem; exact (hkmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    simp [show k ≠ b by omega]

lemma revPoly_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → ℤ[X]) :
    revPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly d (f i) := by
  ext k
  simp only [Polynomial.finsetSum_coeff, coeff_revPoly]
  split_ifs
  · rfl
  · simp

lemma revPoly_mul (a b : ℕ) {p q : ℤ[X]}
    (hp : ∀ k, a < k → p.coeff k = 0) (hq : ∀ k, b < k → q.coeff k = 0) :
    revPoly (a + b) (p * q) = revPoly a p * revPoly b q := by
  ext k
  rw [coeff_revPoly, Polynomial.coeff_mul]
  by_cases hk : k ≤ a + b
  · simp only [hk, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    have hL :
        ∑ x ∈ Finset.antidiagonal (a + b - k), p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal (a + b - k)).filter (fun x => x.1 ≤ a ∧ x.2 ≤ b),
            p.coeff x.1 * q.coeff x.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.antidiagonal (a + b - k))
          (p := fun x => x.1 ≤ a ∧ x.2 ≤ b)]
      have hzero :
          ∑ x ∈ (Finset.antidiagonal (a + b - k)).filter (fun x => ¬(x.1 ≤ a ∧ x.2 ≤ b)),
              p.coeff x.1 * q.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_filter] at hx
        rcases not_and_or.mp hx.2 with h1 | h2
        · rw [hp x.1 (by omega), zero_mul]
        · rw [hq x.2 (by omega), mul_zero]
      rw [hzero, add_zero]
    have hR :
        ∑ y ∈ Finset.antidiagonal k, (revPoly a p).coeff y.1 * (revPoly b q).coeff y.2 =
          ∑ y ∈ (Finset.antidiagonal k).filter (fun y => y.1 ≤ a ∧ y.2 ≤ b),
            p.coeff (a - y.1) * q.coeff (b - y.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.antidiagonal k)
          (p := fun y => y.1 ≤ a ∧ y.2 ≤ b)]
      have hzero :
          ∑ y ∈ (Finset.antidiagonal k).filter (fun y => ¬(y.1 ≤ a ∧ y.2 ≤ b)),
              (revPoly a p).coeff y.1 * (revPoly b q).coeff y.2 = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_filter] at hy
        rcases not_and_or.mp hy.2 with h1 | h2
        · rw [coeff_revPoly a p y.1]; simp only [h1, ↓reduceIte, zero_mul]
        · rw [coeff_revPoly b q y.2]; simp only [h2, ↓reduceIte, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_filter] at hy
      rw [coeff_revPoly a p y.1, coeff_revPoly b q y.2]
      simp only [hy.2.1, hy.2.2, ↓reduceIte]
    rw [hL, hR]
    refine Finset.sum_bij' (fun x _ => (a - x.1, b - x.2)) (fun y _ => (a - y.1, b - y.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      ext <;> dsimp <;> omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      dsimp
      rw [show a - (a - x.1) = x.1 by omega, show b - (b - x.2) = x.2 by omega]
  · simp only [hk, ↓reduceIte]
    symm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_antidiagonal] at hy
    by_cases h1 : y.1 ≤ a
    · have h2 : ¬(y.2 ≤ b) := by omega
      rw [coeff_revPoly b q y.2]; simp only [h2, ↓reduceIte, mul_zero]
    · rw [coeff_revPoly a p y.1]; simp only [h1, ↓reduceIte, zero_mul]

lemma revPoly_X_pow_mul (m d : ℕ) {q : ℤ[X]} (_hq : ∀ k, d < k → q.coeff k = 0) :
    revPoly (m + d) (Polynomial.X ^ m * q) = revPoly d q := by
  ext k
  rw [coeff_revPoly, coeff_revPoly]
  by_cases hkd : k ≤ d
  · have hkmd : k ≤ m + d := by omega
    simp only [hkd, hkmd, ↓reduceIte]
    rw [show m + d - k = m + (d - k) by omega, Polynomial.coeff_X_pow_mul']
    simp
  · by_cases hkmd : k ≤ m + d
    · simp only [hkmd, hkd, ↓reduceIte]
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬(m ≤ m + d - k) by omega]
    · simp [hkmd, hkd]

lemma charPoly_coeff_eq_zero_of_gt (M : FinMatroid α) {F G : Finset α}
    (_hFG : F ⊆ G) {k : ℕ} (hk : M.rk G - M.rk F < k) :
    (M.charPoly F G).coeff k = 0 := by
  rw [charPoly_coeff]
  refine Finset.sum_eq_zero fun H hH => ?_
  rw [mem_interval_iff] at hH
  have h1 := M.rk_mono hH.2.1
  simp only [show ¬(M.rk G - M.rk H = k) by omega, ↓reduceIte]

lemma revPoly_charPoly (M : FinMatroid α) {F G : Finset α}
    (_hFG : F ⊆ G) :
    revPoly (M.rk G - M.rk F) (M.charPoly F G) =
      ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk H - M.rk F) := by
  ext k
  rw [coeff_revPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ M.rk G - M.rk F
  · simp only [hk, ↓reduceIte, M.charPoly_coeff]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    split_ifs with ha hb
    · rfl
    · omega
    · omega
    · rfl
  · simp only [hk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun H hH => ?_
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    simp [show k ≠ M.rk H - M.rk F by omega]

lemma klPoly_coeff_eq_zero_of_gt (M : FinMatroid α) (F G : Finset α) {k : ℕ}
    (hk : M.rk G - M.rk F < k) :
    (M.klPoly F G).coeff k = 0 := by
  rw [klPoly]
  split_ifs with hcond hfeq
  · rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
  · rw [Polynomial.coeff_neg, coeff_lowTrunc]
    have hnot : ¬(k < (M.rk G - M.rk F + 1) / 2) := by omega
    simp [hnot]
  · simp

lemma klPoly_coeff_eq_zero_of_ge_half (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) {k : ℕ}
    (hk : (M.rk G - M.rk F + 1) / 2 ≤ k) :
    (M.klPoly F G).coeff k = 0 := by
  rw [M.klPoly_of_lt hF hG hFG, Polynomial.coeff_neg, coeff_lowTrunc]
  simp [show ¬(k < (M.rk G - M.rk F + 1) / 2) by omega]

private lemma sum_interval_sub_filter {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G H : Finset α} (hHG : H ⊆ G) (g : Finset α → β) :
    ∑ K ∈ M.interval F H, g K = ∑ K ∈ M.interval F G, if K ⊆ H then g K else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext K
  simp only [Finset.mem_filter, mem_interval_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3.trans hHG⟩, h3⟩,
    fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma sum_interval_super_filter {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G H : Finset α} (hFH : F ⊆ H) (g : Finset α → β) :
    ∑ J ∈ M.interval H G, g J = ∑ J ∈ M.interval F G, if H ⊆ J then g J else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, mem_interval_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hFH.trans h2, h3⟩, h2⟩,
    fun ⟨⟨h1, _, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

private lemma sum_interval_mid_filter {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G K J : Finset α} (hFK : F ⊆ K) (hJG : J ⊆ G)
    (g : Finset α → β) :
    ∑ H ∈ M.interval K J, g H =
      ∑ H ∈ M.interval F G, if K ⊆ H ∧ H ⊆ J then g H else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext H
  simp only [Finset.mem_filter, mem_interval_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hFK.trans h2, h3.trans hJG⟩, h2, h3⟩,
    fun ⟨⟨h1, _, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma klPoly_rev_sub_self_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      revPoly d (M.klPoly F G) = ∑ H ∈ M.interval F G, M.charPoly F H * M.klPoly H G
  | 0, F, G, hF, _, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [hint, Finset.sum_singleton, M.charPoly_self hF, M.klPoly_self hF, mul_one]
    ext k
    rw [coeff_revPoly, Polynomial.coeff_one]
    cases k <;> simp [Polynomial.coeff_one]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    let rhs : ℤ[X] := ∑ H ∈ (M.interval F G).erase F, M.charPoly F H * M.klPoly H G
    have hrhs_deg : ∀ k, d + 1 < k → rhs.coeff k = 0 := by
      intro k hk
      dsimp [rhs]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun H hH => ?_
      rw [Finset.mem_erase, mem_interval_iff] at hH
      have h1 := M.rk_mono hH.2.2.1
      have h2 := M.rk_mono hH.2.2.2
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : M.rk H - M.rk F < ij.1
      · rw [M.charPoly_coeff_eq_zero_of_gt hH.2.2.1 hi, zero_mul]
      · rw [M.klPoly_coeff_eq_zero_of_gt H G (by omega), mul_zero]
    have h_antisym : revPoly (d + 1) rhs = -rhs := by
      let term (K H J : Finset α) : ℤ[X] :=
        Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) * (M.charPoly H J * M.klPoly J G)
      have hS_flat1 :
          (∑ H ∈ M.interval F G,
              revPoly (M.rk H - M.rk F) (M.charPoly F H) *
                (∑ J ∈ M.interval H G, M.charPoly H J * M.klPoly J G)) =
            ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ J ∈ M.interval F G,
              if K ⊆ H ∧ H ⊆ J then term K H J else 0 := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [mem_interval_iff] at hH
        rw [M.revPoly_charPoly hH.2.1, Finset.sum_mul, M.sum_interval_sub_filter hH.2.2]
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases hKH : K ⊆ H
        · simp only [hKH, ↓reduceIte, true_and]
          rw [Finset.mul_sum, M.sum_interval_super_filter hH.2.1]
        · simp only [hKH, ↓reduceIte, false_and, Finset.sum_const_zero]
      have hS_flat2 :
          (∑ J ∈ M.interval F G, ∑ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G) =
            ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ J ∈ M.interval F G,
              if K ⊆ H ∧ H ⊆ J then term K H J else 0 := by
        calc
          (∑ J ∈ M.interval F G, ∑ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G)
              = ∑ J ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ H ∈ M.interval F G,
                  if K ⊆ H ∧ H ⊆ J then term K H J else 0 := by
                refine Finset.sum_congr rfl fun J hJ => ?_
                rw [mem_interval_iff] at hJ
                rw [M.sum_interval_sub_filter hJ.2.2]
                refine Finset.sum_congr rfl fun K hK => ?_
                rw [mem_interval_iff] at hK
                split_ifs with hKJ
                · rw [M.sum_interval_mid_filter hK.2.1 hJ.2.2, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun H _ => ?_
                  split_ifs with hcond
                  · simp [term]; ring
                  · simp
                · symm
                  refine Finset.sum_eq_zero fun H _ => ?_
                  simp [show ¬(K ⊆ H ∧ H ⊆ J) from fun ⟨h1, h2⟩ => hKJ (h1.trans h2)]
          _ = ∑ J ∈ M.interval F G, ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G,
                if K ⊆ H ∧ H ⊆ J then term K H J else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ H ∈ M.interval F G, ∑ J ∈ M.interval F G, ∑ K ∈ M.interval F G,
                if K ⊆ H ∧ H ⊆ J then term K H J else 0 := Finset.sum_comm
          _ = ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ J ∈ M.interval F G,
                if K ⊆ H ∧ H ⊆ J then term K H J else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hS_eval :
          (∑ J ∈ M.interval F G, ∑ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G) =
            M.klPoly F G := by
        have hinner : ∀ J ∈ M.interval F G,
            (∑ K ∈ M.interval F J,
                Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                  (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G) =
              if J = F then M.klPoly F G else 0 := by
          intro J hJ
          rw [mem_interval_iff] at hJ
          have hpow : ∀ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                  (∑ H ∈ M.interval K J, M.charPoly H J) =
                Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk J - M.rk F) := by
            intro K hK
            rw [mem_interval_iff] at hK
            rw [M.sum_charPoly_left hK.1 hJ.1 hK.2.2, mul_assoc, ← pow_add]
            have h1 := M.rk_mono hK.2.1
            have h2 := M.rk_mono hK.2.2
            rw [show M.rk K - M.rk F + (M.rk J - M.rk K) = M.rk J - M.rk F by omega]
          rw [← Finset.sum_mul, Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← map_sum,
            M.mu_sum_right hF hJ.1 hJ.2.1]
          by_cases heq : J = F
          · subst heq; simp
          · simp [heq, Ne.symm heq]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
        simp [hmemF]
      have hS_split :
          (∑ H ∈ M.interval F G,
              revPoly (M.rk H - M.rk F) (M.charPoly F H) *
                (∑ J ∈ M.interval H G, M.charPoly H J * M.klPoly J G)) =
            M.klPoly F G + rhs + revPoly (d + 1) rhs := by
        have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
        rw [← Finset.add_sum_erase _ _ hmemF]
        have hF_term :
            revPoly (M.rk F - M.rk F) (M.charPoly F F) *
                (∑ J ∈ M.interval F G, M.charPoly F J * M.klPoly J G) =
              M.klPoly F G + rhs := by
          rw [Nat.sub_self, M.charPoly_self hF]
          have hrev1 : revPoly 0 (1 : ℤ[X]) = 1 := by
            ext k; rw [coeff_revPoly, Polynomial.coeff_one]; cases k <;> simp [Polynomial.coeff_one]
          rw [hrev1, one_mul, ← Finset.add_sum_erase _ _ hmemF, M.charPoly_self hF, one_mul]
        have hrest_term :
            (∑ H ∈ (M.interval F G).erase F,
                revPoly (M.rk H - M.rk F) (M.charPoly F H) *
                  (∑ J ∈ M.interval H G, M.charPoly H J * M.klPoly J G)) =
              revPoly (d + 1) rhs := by
          dsimp [rhs]
          rw [revPoly_sum]
          refine Finset.sum_congr rfl fun H hH => ?_
          rw [Finset.mem_erase, mem_interval_iff] at hH
          have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
          have h1 : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
          have h2 : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
          have hd_eq : (M.rk H - M.rk F) + (M.rk G - M.rk H) = d + 1 := by omega
          have hdec : M.rk G - M.rk H < d + 1 := by omega
          have ih := M.klPoly_rev_sub_self_aux (M.rk G - M.rk H) hH.2.1 hG hH.2.2.2 rfl
          rw [← ih, ← hd_eq, revPoly_mul (M.rk H - M.rk F) (M.rk G - M.rk H)
            (fun k hk => M.charPoly_coeff_eq_zero_of_gt hH.2.2.1 hk)
            (fun k hk => M.klPoly_coeff_eq_zero_of_gt H G hk)]
        rw [hF_term, hrest_term]
      have h_eq : M.klPoly F G + rhs + revPoly (d + 1) rhs = M.klPoly F G := by
        rw [← hS_split, hS_flat1, ← hS_flat2, hS_eval]
      have h_zero : rhs + revPoly (d + 1) rhs = 0 := by
        apply add_left_cancel (a := M.klPoly F G)
        simpa [add_assoc] using h_eq
      exact eq_neg_of_add_eq_zero_right h_zero
    have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
    rw [← Finset.add_sum_erase _ _ hmemF, M.charPoly_self hF, one_mul]
    change revPoly (d + 1) (M.klPoly F G) = M.klPoly F G + rhs
    have hP_def : M.klPoly F G = -lowTrunc ((d + 1 + 1) / 2) rhs := by
      have h := M.klPoly_of_lt hF hG hlt
      rwa [hd] at h
    ext k
    rw [coeff_revPoly, Polynomial.coeff_add, hP_def, Polynomial.coeff_neg, coeff_lowTrunc]
    have hanti_k : ∀ m ≤ d + 1, rhs.coeff (d + 1 - m) = -rhs.coeff m := fun m hm => by
      have h := congrArg (fun p : ℤ[X] => p.coeff m) h_antisym
      rw [coeff_revPoly, Polynomial.coeff_neg] at h
      simpa [hm] using h
    by_cases hk_le : k ≤ d + 1
    · simp only [hk_le, ↓reduceIte, Polynomial.coeff_neg, coeff_lowTrunc]
      by_cases hk_lo : k < (d + 1 + 1) / 2
      · have hdk_not : ¬(d + 1 - k < (d + 1 + 1) / 2) := by omega
        simp only [hk_lo, hdk_not, ↓reduceIte]; ring
      · have hdk_le : d + 1 - k ≤ d + 1 := by omega
        by_cases hdk_lo : d + 1 - k < (d + 1 + 1) / 2
        · simp only [hk_lo, hdk_lo, ↓reduceIte, hanti_k k hk_le]; ring
        · have hmid : d + 1 - k = k := by omega
          have hanti_mid := hanti_k k hk_le
          rw [hmid] at hanti_mid
          have hrhs0 : rhs.coeff k = 0 := by omega
          simp only [hk_lo, hdk_lo, ↓reduceIte, hrhs0]; ring
    · simp only [hk_le, ↓reduceIte, Polynomial.coeff_neg, coeff_lowTrunc,
        show ¬(k < (d + 1 + 1) / 2) by omega, hrhs_deg k (by omega)]; ring
termination_by d _ _ _ _ _ _ => d
decreasing_by omega

lemma klPoly_rev_eq_sum (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    revPoly (M.rk G - M.rk F) (M.klPoly F G) =
      ∑ H ∈ M.interval F G, M.charPoly F H * M.klPoly H G :=
  M.klPoly_rev_sub_self_aux (M.rk G - M.rk F) hF hG hFG rfl

/-- **Proudfoot–Xu–Young (2018) Palindromicity Theorem:** For every finite matroid `M`,
`t^{rank M} Z_M(t^{-1}) = Z_M(t)`. -/
theorem zPoly_rev_eq_self (M : FinMatroid α) :
    revPoly M.rank M.zPoly = M.zPoly := by
  have hF0 : M.IsFlat M.botFlat := M.isFlat_botFlat
  have hG : M.IsFlat Finset.univ := M.isFlat_univ
  unfold zPoly
  rw [M.rk_botFlat, revPoly_sum]
  have hterm : ∀ F ∈ M.interval M.botFlat Finset.univ,
      revPoly M.rank (Polynomial.X ^ (M.rk F - 0) * M.klPoly F Finset.univ) =
        ∑ H ∈ M.interval F Finset.univ, M.charPoly F H * M.klPoly H Finset.univ := by
    intro F hF
    rw [mem_interval_iff] at hF
    have hle : M.rk F ≤ M.rank := M.rk_mono (Finset.subset_univ F)
    rw [Nat.sub_zero, ← show M.rk F + (M.rank - M.rk F) = M.rank by omega,
      revPoly_X_pow_mul (M.rk F) (M.rank - M.rk F)
        (fun k hk => M.klPoly_coeff_eq_zero_of_gt F Finset.univ hk)]
    exact M.klPoly_rev_eq_sum hF.1 hG hF.2.2
  rw [Finset.sum_congr rfl hterm]
  have hflat :
      ∑ F ∈ M.interval M.botFlat Finset.univ,
          ∑ H ∈ M.interval F Finset.univ, M.charPoly F H * M.klPoly H Finset.univ =
        ∑ F ∈ M.interval M.botFlat Finset.univ, ∑ H ∈ M.interval M.botFlat Finset.univ,
          if F ⊆ H then M.charPoly F H * M.klPoly H Finset.univ else 0 := by
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [mem_interval_iff] at hF
    exact M.sum_interval_super_filter hF.2.1 (fun H => M.charPoly F H * M.klPoly H Finset.univ)
  rw [hflat, Finset.sum_comm]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [mem_interval_iff] at hH
  rw [← M.sum_interval_sub_filter hH.2.2 (fun F => M.charPoly F H * M.klPoly H Finset.univ),
    ← Finset.sum_mul, M.sum_charPoly_left hF0 hH.1 hH.2.1, M.rk_botFlat]

lemma zPoly_coeff_symm (M : FinMatroid α) {k : ℕ} (hk : k ≤ M.rank) :
    M.zPoly.coeff (M.rank - k) = M.zPoly.coeff k := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) M.zPoly_rev_eq_self
  rw [coeff_revPoly] at h
  simpa [hk] using h

lemma zPoly_coeff_eq_zero_of_gt (M : FinMatroid α) {k : ℕ}
    (hk : M.rank < k) : M.zPoly.coeff k = 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) M.zPoly_rev_eq_self
  rw [coeff_revPoly] at h
  have hnot : ¬(k ≤ M.rank) := by omega
  simpa [hnot] using h.symm

/-! ### 5. Ranks 1..3 `klPoly` Closed Forms and Universal Formulas for `z_0, z_1, z_2` -/

noncomputable def c1 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 1).card
noncomputable def c2 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 2).card
noncomputable def c12 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂

private lemma coeff_lin_add (a b : ℤ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 0 = a ∧
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b ∧
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X] <;>
    simp

private lemma coeff_lin_add_ext (a b : ℤ) (k : ℕ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff k =
      if k = 0 then a else if k = 1 then b else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  rcases k with _ | _ | k <;> simp

private lemma coeff_quad_add_ext (a b c : ℤ) (k : ℕ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).coeff k =
      if k = 0 then a else if k = 1 then b else if k = 2 then c else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | k <;> simp

lemma mu_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.mu F G = -1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp [M.slice_zero hF hFG, M.mu_self hF]

lemma charPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.charPoly F G = Polynomial.X - 1 := by
  unfold charPoly
  rw [M.sum_interval_eq_sum_slices hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, M.slice_top_of_eq hG hFG hd]
  simp [M.mu_self hF, M.mu_rk1 hF hG hFG hd, hd, sub_eq_add_neg]

lemma klPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.klPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (1 + 1) = {1} := by decide
  rw [hIco, Finset.sum_singleton, M.slice_top_of_eq hG hFG hd]
  rw [Finset.sum_singleton, M.charPoly_rk1 hF hG hFG hd, M.klPoly_self hG, mul_one]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc, Polynomial.coeff_one]
  cases k <;> simp

lemma mu_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.mu F G = M.c1 F G - 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have hsum1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun H hH => ?_
          rw [mem_slice_iff] at hH
          exact M.mu_rk1 hF hH.1 hH.2.1 (by omega)
      _ = - M.c1 F G := by simp [c1]
  rw [hsum1]; ring

lemma charPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.charPoly F G =
      Polynomial.X ^ 2 - Polynomial.C (M.c1 F G) * Polynomial.X + Polynomial.C (M.c1 F G - 1) := by
  unfold charPoly
  rw [M.sum_interval_eq_sum_slices hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, M.slice_top_of_eq hG hFG hd]
  rw [Finset.sum_singleton, Finset.sum_singleton, M.mu_self hF, M.mu_rk2 hF hG hFG hd, hd]
  have hsum1 : ∑ H ∈ M.slice F G 1, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H) =
      - Polynomial.C (M.c1 F G) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 1, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)
          = ∑ _H ∈ M.slice F G 1, (- Polynomial.X : ℤ[X]) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            rw [mem_slice_iff] at hH
            have h1 : M.rk G - M.rk H = 1 := by omega
            rw [M.mu_rk1 hF hH.1 hH.2.1 (by omega), h1]; simp
      _ = - Polynomial.C (M.c1 F G) * Polynomial.X := by
            simp [c1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1]
  simp only [Nat.sub_self, pow_zero, mul_one, map_one, one_mul]
  ring

lemma klPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.klPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (2 + 1) = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide), M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]
  rw [M.charPoly_rk2 hF hG hFG hd, M.klPoly_self hG, mul_one]
  have hsum1 : ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G =
      Polynomial.C (M.c1 F G) * (Polynomial.X - 1) := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (Polynomial.X - 1 : ℤ[X]) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            rw [mem_slice_iff] at hH
            rw [M.charPoly_rk1 hF hH.1 hH.2.1 (by omega), M.klPoly_rk1 hH.1 hG hH.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (M.c1 F G) * (Polynomial.X - 1) := by
            simp [c1, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum1]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc, Polynomial.coeff_one]
  cases k <;> simp

lemma mu_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.mu F G = -1 + M.c1 F G + M.c2 F G - M.c12 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have h1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk1 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c1 F G := by simp [c1]
  have h2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    calc ∑ H ∈ M.slice F G 2, M.mu F H = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk2 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

lemma charPoly_rk3_coeff (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    (M.charPoly F G).coeff 0 = -1 + M.c1 F G + M.c2 F G - M.c12 F G ∧
    (M.charPoly F G).coeff 1 = M.c12 F G - M.c2 F G ∧
    (M.charPoly F G).coeff 2 = - M.c1 F G := by
  have hcoeff : ∀ k, (M.charPoly F G).coeff k =
      ∑ r ∈ Finset.range 4, ∑ H ∈ M.slice F G r, if M.rk G - M.rk H = k then M.mu F H else 0 := fun k => by
    rw [M.charPoly_coeff F G k, M.sum_interval_eq_sum_slices hFG hd]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 0 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = M.mu F G := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3, M.mu_rk3 hF hG hFG hd]; ring
  · rw [hcoeff 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 1 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = M.c12 F G - M.c2 F G := by
      calc ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) := by
              refine Finset.sum_congr rfl fun H hH => ?_
              have hh := (M.mem_slice_iff).mp hH
              simp [show M.rk G - M.rk H = 1 by omega, M.mu_rk2 hF hh.1 hh.2.1 (by omega)]
        _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3]; ring
  · rw [hcoeff 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 2 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = - M.c1 F G := by
      calc ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
            = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun H hH => ?_
              have hh := (M.mem_slice_iff).mp hH
              simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk1 hF hh.1 hh.2.1 (by omega)]
        _ = - M.c1 F G := by simp [c1]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3]; ring

lemma klPoly_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.klPoly F G = 1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (3 + 1) = {1, 2, 3} := by decide
  rw [hIco]
  have hsum : ∑ k ∈ ({1, 2, 3} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G =
      (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) + M.charPoly F G := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  rw [hsum]
  have hs1 : ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G =
      Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (Polynomial.X - 1 : ℤ[X]) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G) * Polynomial.X := by
            simp [c1, Finset.sum_const, nsmul_eq_mul, map_neg]; ring
  have hs2 : ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G =
      Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, (Polynomial.X ^ 2 - Polynomial.C (M.c1 F H) * Polynomial.X + Polynomial.C (M.c1 F H - 1)) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
          Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum,
              Finset.sum_const, nsmul_eq_mul, mul_one]
            simp only [c2, c12, map_sub, map_neg, map_natCast]
            ring
  have hc3 := M.charPoly_rk3_coeff hF hG hFG hd
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc]
  rw [show (1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X) =
      (Polynomial.C 1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X) by simp]
  rw [coeff_lin_add_ext]
  match k with
  | 0 =>
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hs1, hs2,
      (coeff_lin_add (-M.c1 F G) (M.c1 F G)).1, coeff_quad_add_ext, hc3.1]
    simp; ring
  | 1 =>
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hs1, hs2,
      (coeff_lin_add (-M.c1 F G) (M.c1 F G)).2.1, coeff_quad_add_ext, hc3.2.1]
    simp; ring
  | k + 2 =>
    simp only [show ¬(k + 2 < (3 + 1) / 2) by omega, ↓reduceIte, neg_zero,
      show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega]

lemma zPoly_coeff_eq_sum_slices (M : FinMatroid α) (k : ℕ) :
    M.zPoly.coeff k =
      ∑ s ∈ Finset.range (M.rank + 1), ∑ F ∈ M.slice M.botFlat Finset.univ s,
        if s ≤ k then (M.klPoly F Finset.univ).coeff (k - s) else 0 := by
  unfold zPoly
  rw [M.rk_botFlat, Polynomial.finsetSum_coeff]
  have hd : M.rk Finset.univ - M.rk M.botFlat = M.rank := by rw [M.rk_botFlat, Nat.sub_zero]; rfl
  rw [M.sum_interval_eq_sum_slices (Finset.subset_univ _) hd]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun F hF => ?_
  have hh := (M.mem_slice_iff).mp hF
  have hrk : M.rk F - 0 = s := by rw [hh.2.2.2, M.rk_botFlat]; omega
  rw [hrk, Polynomial.coeff_X_pow_mul']

lemma zPoly_coeff_top (M : FinMatroid α) : M.zPoly.coeff M.rank = 1 := by
  rw [M.zPoly_coeff_eq_sum_slices M.rank]
  rw [Finset.sum_eq_single M.rank]
  · have hd : M.rk Finset.univ - M.rk M.botFlat = M.rank := by rw [M.rk_botFlat, Nat.sub_zero]; rfl
    rw [M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ _) hd, Finset.sum_singleton]
    simp [M.klPoly_self M.isFlat_univ]
  · intro s hs hne
    have hslt : s < M.rank := by have := Finset.mem_range.mp hs; omega
    refine Finset.sum_eq_zero fun F hF => ?_
    have hh := (M.mem_slice_iff).mp hF
    have hrk : M.rk F = s := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
    have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = s at hrk; omega⟩
    simp only [show s ≤ M.rank by omega, ↓reduceIte]
    exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 M.isFlat_univ hlt
      (by change (M.rank - M.rk F + 1) / 2 ≤ M.rank - s; omega)
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

lemma zPoly_coeff_zero (M : FinMatroid α) : M.zPoly.coeff 0 = 1 := by
  have h := M.zPoly_coeff_symm (k := 0) (Nat.zero_le _)
  rw [Nat.sub_zero, M.zPoly_coeff_top] at h
  exact h.symm

lemma zPoly_coeff_sub_one (M : FinMatroid α) (hr : 1 ≤ M.rank) :
    M.zPoly.coeff (M.rank - 1) = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) := by
  rw [M.zPoly_coeff_eq_sum_slices (M.rank - 1)]
  rw [Finset.sum_eq_single (M.rank - 1)]
  · calc ∑ F ∈ M.slice M.botFlat Finset.univ (M.rank - 1),
            (if M.rank - 1 ≤ M.rank - 1 then (M.klPoly F Finset.univ).coeff (M.rank - 1 - (M.rank - 1)) else 0)
        = ∑ _F ∈ M.slice M.botFlat Finset.univ (M.rank - 1), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun F hF => ?_
          have hh := (M.mem_slice_iff).mp hF
          have hrk : M.rk F = M.rank - 1 := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
          simp only [le_rfl, ↓reduceIte, Nat.sub_self,
            M.klPoly_rk1 hh.1 M.isFlat_univ hh.2.2.1 (by change M.rank - M.rk F = 1; omega)]
          simp
      _ = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) := by simp
  · intro s hs hne
    have hsle : s ≤ M.rank := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine Finset.sum_eq_zero fun F hF => ?_
    by_cases hle : s ≤ M.rank - 1
    · simp only [hle, ↓reduceIte]
      have hh := (M.mem_slice_iff).mp hF
      have hrk : M.rk F = s := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
      have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = s at hrk; omega⟩
      exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 M.isFlat_univ hlt
        (by change (M.rank - M.rk F + 1) / 2 ≤ M.rank - 1 - s; omega)
    · simp only [hle, ↓reduceIte]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim

lemma zPoly_coeff_one (M : FinMatroid α) (hr : 1 ≤ M.rank) :
    M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) := by
  have h := M.zPoly_coeff_symm (k := 1) hr
  rw [M.zPoly_coeff_sub_one hr] at h
  exact h.symm

lemma zPoly_coeff_sub_two (M : FinMatroid α) (hr : 4 ≤ M.rank) :
    M.zPoly.coeff (M.rank - 2) =
      ((M.slice M.botFlat Finset.univ (M.rank - 2)).card : ℤ) +
      ∑ F ∈ M.slice M.botFlat Finset.univ (M.rank - 3),
        (((M.slice F Finset.univ 2).card : ℤ) - ((M.slice F Finset.univ 1).card : ℤ)) := by
  rw [M.zPoly_coeff_eq_sum_slices (M.rank - 2)]
  have hmem2 : M.rank - 2 ∈ Finset.range (M.rank + 1) := Finset.mem_range.mpr (by omega)
  have hmem3 : M.rank - 3 ∈ (Finset.range (M.rank + 1)).erase (M.rank - 2) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hmem2, ← Finset.add_sum_erase _ _ hmem3]
  have hrest :
      ∑ s ∈ ((Finset.range (M.rank + 1)).erase (M.rank - 2)).erase (M.rank - 3),
        ∑ F ∈ M.slice M.botFlat Finset.univ s,
          (if s ≤ M.rank - 2 then (M.klPoly F Finset.univ).coeff (M.rank - 2 - s) else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun F hF => ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hs
    by_cases hle : s ≤ M.rank - 2
    · simp only [hle, ↓reduceIte]
      have hh := (M.mem_slice_iff).mp hF
      have hrk : M.rk F = s := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
      have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = s at hrk; omega⟩
      exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 M.isFlat_univ hlt
        (by change (M.rank - M.rk F + 1) / 2 ≤ M.rank - 2 - s; omega)
    · simp only [hle, ↓reduceIte]
  have ht2 :
      ∑ F ∈ M.slice M.botFlat Finset.univ (M.rank - 2),
        (if M.rank - 2 ≤ M.rank - 2 then (M.klPoly F Finset.univ).coeff (M.rank - 2 - (M.rank - 2)) else 0) =
      ((M.slice M.botFlat Finset.univ (M.rank - 2)).card : ℤ) := by
    calc _ = ∑ _F ∈ M.slice M.botFlat Finset.univ (M.rank - 2), (1 : ℤ) := by
            refine Finset.sum_congr rfl fun F hF => ?_
            have hh := (M.mem_slice_iff).mp hF
            have hrk : M.rk F = M.rank - 2 := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
            simp only [le_rfl, ↓reduceIte, Nat.sub_self,
              M.klPoly_rk2 hh.1 M.isFlat_univ hh.2.2.1 (by change M.rank - M.rk F = 2; omega)]
            simp
      _ = ((M.slice M.botFlat Finset.univ (M.rank - 2)).card : ℤ) := by simp
  have ht3 :
      ∑ F ∈ M.slice M.botFlat Finset.univ (M.rank - 3),
        (if M.rank - 3 ≤ M.rank - 2 then (M.klPoly F Finset.univ).coeff (M.rank - 2 - (M.rank - 3)) else 0) =
      ∑ F ∈ M.slice M.botFlat Finset.univ (M.rank - 3),
        (((M.slice F Finset.univ 2).card : ℤ) - ((M.slice F Finset.univ 1).card : ℤ)) := by
    refine Finset.sum_congr rfl fun F hF => ?_
    have hh := (M.mem_slice_iff).mp hF
    have hrk : M.rk F = M.rank - 3 := by rw [hh.2.2.2, M.rk_botFlat, zero_add]
    simp only [show M.rank - 3 ≤ M.rank - 2 by omega, ↓reduceIte,
      show M.rank - 2 - (M.rank - 3) = 1 by omega,
      M.klPoly_rk3 hh.1 M.isFlat_univ hh.2.2.1 (by change M.rank - M.rk F = 3; omega)]
    rw [show (1 + Polynomial.C (M.c2 F Finset.univ - M.c1 F Finset.univ) * Polynomial.X) =
        (Polynomial.C 1 + Polynomial.C (M.c2 F Finset.univ - M.c1 F Finset.univ) * Polynomial.X) by simp]
    rw [(coeff_lin_add 1 _).2.1]
    rfl
  rw [ht2, ht3, hrest, add_zero]

lemma zPoly_coeff_two (M : FinMatroid α) (hr : 4 ≤ M.rank) :
    M.zPoly.coeff 2 =
      ((M.slice M.botFlat Finset.univ (M.rank - 2)).card : ℤ) +
      ∑ F ∈ M.slice M.botFlat Finset.univ (M.rank - 3),
        (((M.slice F Finset.univ 2).card : ℤ) - ((M.slice F Finset.univ 1).card : ℤ)) := by
  have h := M.zPoly_coeff_symm (k := 2) (by omega)
  rw [M.zPoly_coeff_sub_two hr] at h
  exact h.symm

end ZmRank5RealRoots.FinMatroid
