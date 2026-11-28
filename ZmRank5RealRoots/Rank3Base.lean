module

public import ZmRank5RealRoots.Palindromic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Positivity

/-!
# Core Linear-Algebraic Lemma for Rank-3 Geometric Lattices

Proves the unified bipartite incidence theorem (`exists_incidence_inj_of_pair_unique`) over `ℚ`
using the positive-definite Gram identity
`∑ j, (∑ i, B i j * u i)^2 = ∑ i, (deg(i) - 1) * (u i)^2 + (∑ i, u i)^2`
and Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`),
yielding both:
1. Point-to-line incidence injection in every rank-3 interval `[F, univ]` of a `FinMatroid`.
2. Disjoint-line-pair upper bound `|L| - |V| ≤ p(F)` via the 6-line independent-set deletion lemma.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ZmRank5RealRoots.FinMatroid

/-! ### 1. Abstract Bipartite Incidence Injection (Gram Positivity + Hall's Marriage Theorem) -/

/-- If every left vertex `i : ι` has at least `2` right neighbors under `R : ι → κ → Prop`
and every two distinct left vertices share a unique common right neighbor, then the incidence
rows over `ℚ` are linearly independent. -/
theorem incidence_rows_linearIndependent
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : ι → κ → Prop) [DecidableRel R]
    (hdeg : ∀ i : ι, 2 ≤ (Finset.univ.filter (fun j => R i j)).card)
    (hpair : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (Finset.univ.filter (fun j => R i₁ j ∧ R i₂ j)).card = 1) :
    LinearIndependent ℚ (fun (i : ι) (j : κ) => if R i j then (1 : ℚ) else 0) := by
  let B : ι → κ → ℚ := fun i j => if R i j then 1 else 0
  have hgram : ∀ i₁ i₂ : ι,
      ∑ j : κ, B i₁ j * B i₂ j =
        if i₁ = i₂ then ((Finset.univ.filter (fun j => R i₁ j)).card : ℚ) else 1 := by
    intro i₁ i₂
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte, B]
      calc ∑ j : κ, (if R i₁ j then (1 : ℚ) else 0) * (if R i₁ j then 1 else 0)
            = ∑ j : κ, if R i₁ j then (1 : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ((Finset.univ.filter (fun j => R i₁ j)).card : ℚ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [heq, ↓reduceIte, B]
      have h1 : ∑ j : κ, (if R i₁ j then (1 : ℚ) else 0) * (if R i₂ j then 1 else 0) =
          ∑ j : κ, if R i₁ j ∧ R i₂ j then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => by
          by_cases h1 : R i₁ j <;> by_cases h2 : R i₂ j <;> simp [h1, h2]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hpair i₁ i₂ heq, Nat.cast_one]
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have hzero_j : ∀ j : κ, ∑ i : ι, u i * B i j = 0 := by
    intro j
    have hj := congrFun hu j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B] using hj
  have hquad0 : ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hzero_j j, sq, mul_zero]
  have hexpand :
      ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2 =
        (∑ i : ι, (((Finset.univ.filter (fun j => R i j)).card : ℚ) - 1) * (u i) ^ 2) +
          (∑ i : ι, u i) ^ 2 := by
    have hL :
        ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2 =
          ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) := by
      calc ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2
            = ∑ j : κ, ∑ i₁ : ι, ∑ i₂ : ι, (u i₁ * B i₁ j) * (u i₂ * B i₂ j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [sq, Finset.sum_mul_sum]
          _ = ∑ i₁ : ι, ∑ j : κ, ∑ i₂ : ι, (u i₁ * B i₁ j) * (u i₂ * B i₂ j) := Finset.sum_comm
          _ = ∑ i₁ : ι, ∑ i₂ : ι, ∑ j : κ, (u i₁ * B i₁ j) * (u i₂ * B i₂ j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) := by
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    have hR :
        ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) =
          (∑ i : ι, (((Finset.univ.filter (fun j => R i j)).card : ℚ) - 1) * (u i) ^ 2) +
            ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      have hsplit :
          ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) =
            ∑ i₂ : ι,
              ((if i₁ = i₂ then (((Finset.univ.filter (fun j => R i₁ j)).card : ℚ) - 1) * (u i₁) ^ 2 else 0) +
                u i₁ * u i₂) := by
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [hgram i₁ i₂]
        by_cases heq : i₁ = i₂
        · subst heq; simp only [↓reduceIte]; ring
        · simp only [heq, ↓reduceIte]; ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i₁]
      simp
    rw [hL, hR, sq, Finset.sum_mul_sum]
  rw [hexpand] at hquad0
  have hsq_nonneg : 0 ≤ (∑ i : ι, u i) ^ 2 := sq_nonneg _
  have hterm_ge : ∀ i : ι, (u i) ^ 2 ≤
      (((Finset.univ.filter (fun j => R i j)).card : ℚ) - 1) * (u i) ^ 2 := by
    intro i
    have hd : (2 : ℚ) ≤ ((Finset.univ.filter (fun j => R i j)).card : ℚ) := by
      exact_mod_cast hdeg i
    nlinarith [sq_nonneg (u i)]
  have hsum_le : ∑ i : ι, (u i) ^ 2 ≤ 0 := by
    have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm_ge i)
    linarith
  have hsum_eq0 : ∑ i : ι, (u i) ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
  intro i
  have hsq0 : (u i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))).mp hsum_eq0 i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq0

/-- **Unified Incidence Injection Theorem:** Under the hypotheses of
`incidence_rows_linearIndependent`, there exists an injection `φ : ι → κ` with `R i (φ i)` for
all `i : ι` (and in particular `Fintype.card ι ≤ Fintype.card κ`). -/
theorem exists_incidence_inj_of_pair_unique
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : ι → κ → Prop) [DecidableRel R]
    (hdeg : ∀ i : ι, 2 ≤ (Finset.univ.filter (fun j => R i j)).card)
    (hpair : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (Finset.univ.filter (fun j => R i₁ j ∧ R i₂ j)).card = 1) :
    ∃ φ : ι → κ, Function.Injective φ ∧ ∀ i : ι, R i (φ i) := by
  have hli := incidence_rows_linearIndependent R hdeg hpair
  let t : ι → Finset κ := fun i => Finset.univ.filter (fun j => R i j)
  have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    let v : {i // i ∈ s} → ({j // j ∈ T} → ℚ) := fun i j => if R i.1 j.1 then 1 else 0
    have hv : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let u : ι → ℚ := fun i => if hi : i ∈ s then c ⟨i, hi⟩ else 0
      have hu : ∑ i : ι, u i • (fun j : κ => if R i j then (1 : ℚ) else 0) = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hj : j ∈ T
        · have hcj := congrFun hc ⟨j, hj⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hcj
          have hsub :
              ∑ i : ι, u i * (if R i j then (1 : ℚ) else 0) =
                ∑ i ∈ s, u i * (if R i j then (1 : ℚ) else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ s)]
            intro i _ his
            simp [u, his]
          rw [hsub, ← Finset.sum_coe_sort s (fun i => u i * (if R i j then (1 : ℚ) else 0))]
          convert hcj using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [u, i.2]
        · refine Finset.sum_eq_zero fun i _ => ?_
          by_cases his : i ∈ s
          · have hnotR : ¬ R i j := by
              intro hR
              exact hj (Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hR⟩⟩)
            simp [hnotR]
          · simp [u, his]
      have hu0 := (Fintype.linearIndependent_iff.mp hli) u hu
      intro i
      have hi0 := hu0 i.1
      simpa [u, i.2] using hi0
    have hcard := (Pi.basisFun ℚ {j // j ∈ T}).card_le_card_of_linearIndependent hv
    simpa [Fintype.card_coe] using hcard
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  exact ⟨φ, hφ_inj, fun i => (Finset.mem_filter.mp (hφ_mem i)).2⟩

theorem card_le_of_pair_unique
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : ι → κ → Prop) [DecidableRel R]
    (hdeg : ∀ i : ι, 2 ≤ (Finset.univ.filter (fun j => R i j)).card)
    (hpair : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (Finset.univ.filter (fun j => R i₁ j ∧ R i₂ j)).card = 1) :
    Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨φ, hφ_inj, _⟩ := exists_incidence_inj_of_pair_unique R hdeg hpair
  exact Fintype.card_le_of_injective φ hφ_inj

/-! ### 2. Six-Line Independent-Set Deletion Lemma -/

/-- Deleting one endpoint per edge in `E` leaves a subset `I ⊆ L` containing no edge of `E`
with `|L| ≤ |I| + |E|`. -/
lemma exists_indep_subset_of_edges {β : Type*} [DecidableEq β] (L : Finset β) :
    ∀ E : Finset (Finset β),
      (∀ e ∈ E, e.Nonempty) →
      ∃ I ⊆ L, L.card ≤ I.card + E.card ∧ ∀ e ∈ E, ¬(e ⊆ I) := by
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨L, Finset.Subset.rfl, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert e E he ih =>
    intro hne
    obtain ⟨I', hI'L, hcard, hno⟩ := ih (fun e' he' => hne e' (Finset.mem_insert_of_mem he'))
    obtain ⟨x, hx⟩ := hne e (Finset.mem_insert_self e E)
    refine ⟨I'.erase x, (Finset.erase_subset x I').trans hI'L, ?_, ?_⟩
    · have h1 : I'.card ≤ (I'.erase x).card + 1 := by
        by_cases hxI : x ∈ I'
        · rw [Finset.card_erase_of_mem hxI]; have := Finset.card_pos.mpr ⟨x, hxI⟩; omega
        · rw [Finset.erase_eq_of_notMem hxI]; omega
      rw [Finset.card_insert_of_notMem he]
      omega
    · intro e' he' hsub
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact (Finset.notMem_erase x I') (hsub hx)
      · exact hno e' he' (hsub.trans (Finset.erase_subset x I'))

/-! ### 3. Rank-3 Interval Applications on `FinMatroid` -/

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma rank3_atom_deg_ge_two (M : FinMatroid α) {F : Finset α}
    (_hF : M.IsFlat F) (hd : M.rank - M.rk F = 3)
    (P : {P // P ∈ M.slice F Finset.univ 1}) :
    2 ≤ (Finset.univ.filter (fun H : {H // H ∈ M.slice F Finset.univ 2} => P.1 ⊆ H.1)).card := by
  have hp := (M.mem_slice_iff).mp P.2
  have hle : M.rk F ≤ M.rank := M.rk_mono (Finset.subset_univ F)
  have h2 := M.card_slice_one_ge_two hp.1 M.isFlat_univ (Finset.subset_univ P.1) (by
    change 2 ≤ M.rank - M.rk P.1; omega)
  have hsub : M.slice P.1 Finset.univ 1 ⊆
      (Finset.univ.filter (fun H : {H // H ∈ M.slice F Finset.univ 2} => P.1 ⊆ H.1)).image Subtype.val := by
    intro H hH
    have hh := (M.mem_slice_iff).mp hH
    have hH2 : H ∈ M.slice F Finset.univ 2 :=
      (M.mem_slice_iff).mpr ⟨hh.1, hp.2.1.trans hh.2.1, hh.2.2.1, by omega⟩
    exact Finset.mem_image.mpr ⟨⟨H, hH2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2.1⟩, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  omega

private lemma rank3_two_atoms_unique_line (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) (_hd : M.rank - M.rk F = 3)
    (P₁ P₂ : {P // P ∈ M.slice F Finset.univ 1}) (hne : P₁ ≠ P₂) :
    (Finset.univ.filter (fun H : {H // H ∈ M.slice F Finset.univ 2} => P₁.1 ⊆ H.1 ∧ P₂.1 ⊆ H.1)).card = 1 := by
  have hp1 := (M.mem_slice_iff).mp P₁.2
  have hp2 := (M.mem_slice_iff).mp P₂.2
  have hne_val : P₁.1 ≠ P₂.1 := fun h => hne (Subtype.ext h)
  have hnot_sub : ¬(P₂.1 ⊆ P₁.1) := by
    intro hsub
    exact hne_val (M.eq_of_subset_of_rk_eq hp2.1 hsub (by omega)).symm
  obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot_sub
  have hxF : x ∉ F := fun hxF => hx1 (hp1.2.1 hxF)
  let H₀ := M.cl (insert x P₁.1)
  have hH₀_mem : H₀ ∈ M.slice F Finset.univ 2 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, hp1.2.1.trans ((Finset.subset_insert x P₁.1).trans (M.subset_cl _)),
     Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ hp1.1 hx1, hp1.2.2.2]⟩
  have hP₁H₀ : P₁.1 ⊆ H₀ := (Finset.subset_insert x P₁.1).trans (M.subset_cl _)
  have hP₂_eq : M.cl (insert x F) = P₂.1 := by
    have hsub : M.cl (insert x F) ⊆ P₂.1 := M.cl_subset_of_isFlat hp2.1 (Finset.insert_subset hx2 hp2.2.1)
    exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub (by rw [M.rk_cl_insert_eq_succ hF hxF, hp2.2.2.2])
  have hP₂H₀ : P₂.1 ⊆ H₀ := by
    rw [← hP₂_eq]
    exact M.cl_subset_of_isFlat (M.isFlat_cl _)
      (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x P₁.1)) (hp1.2.1.trans hP₁H₀))
  have heq_sing :
      Finset.univ.filter (fun H : {H // H ∈ M.slice F Finset.univ 2} => P₁.1 ⊆ H.1 ∧ P₂.1 ⊆ H.1) =
        {⟨H₀, hH₀_mem⟩} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hh := (M.mem_slice_iff).mp H.2
      have hH₀H : H₀ ⊆ H.1 := M.cl_subset_of_isFlat hh.1 (Finset.insert_subset (h2 hx2) h1)
      have hH₀rk : M.rk H₀ = M.rk H.1 := by
        rw [((M.mem_slice_iff).mp hH₀_mem).2.2.2, hh.2.2.2]
      exact Subtype.ext (M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hH₀H hH₀rk).symm
    · rintro rfl
      exact ⟨hP₁H₀, hP₂H₀⟩
  rw [heq_sing, Finset.card_singleton]

/-- **Lemma 3.1(1) (Point-to-Line Injection):** For every flat `F` of corank `3` (`M.rank - M.rk F = 3`),
there is an injection from rank-`(rk F + 1)` flats above `F` to rank-`(rk F + 2)` flats above `F`
respecting inclusion (`P ⊆ φ P`). -/
theorem rank3_exists_point_to_line_inj (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) (hd : M.rank - M.rk F = 3) :
    ∃ φ : {P // P ∈ M.slice F Finset.univ 1} → {H // H ∈ M.slice F Finset.univ 2},
      Function.Injective φ ∧ ∀ P, P.1 ⊆ (φ P).1 :=
  exists_incidence_inj_of_pair_unique
    (fun (P : {P // P ∈ M.slice F Finset.univ 1}) (H : {H // H ∈ M.slice F Finset.univ 2}) => P.1 ⊆ H.1)
    (M.rank3_atom_deg_ge_two hF hd) (M.rank3_two_atoms_unique_line hF hd)

/-- In particular, `|V| ≤ |L|` in every rank-3 interval `[F, univ]`. -/
theorem rank3_points_le_lines (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) (hd : M.rank - M.rk F = 3) :
    (M.slice F Finset.univ 1).card ≤ (M.slice F Finset.univ 2).card := by
  have h := card_le_of_pair_unique
    (fun (P : {P // P ∈ M.slice F Finset.univ 1}) (H : {H // H ∈ M.slice F Finset.univ 2}) => P.1 ⊆ H.1)
    (M.rank3_atom_deg_ge_two hF hd) (M.rank3_two_atoms_unique_line hF hd)
  simpa [Fintype.card_coe] using h

/-- Intersection of all sets in a nonempty family `e : Finset (Finset α)`. -/
noncomputable def meetOfPair (e : Finset (Finset α)) : Finset α :=
  Finset.univ.filter (fun x => ∀ H ∈ e, x ∈ H)

lemma meetOfPair_pair (H₁ H₂ : Finset α) :
    meetOfPair ({H₁, H₂} : Finset (Finset α)) = H₁ ∩ H₂ := by
  ext x
  simp [meetOfPair]

/-- **Lemma 3.1(2) (Disjoint-Line-Pair Upper Bound):** For every flat `F` of corank `3`,
`|L| ≤ |V| + p(F)`, where `p(F)` is the number of unordered pairs `{H₁, H₂}` of hyperplanes
above `F` whose intersection is `F`. -/
theorem rank3_lines_le_points_add_disjoint_pairs (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) (_hd : M.rank - M.rk F = 3) :
    (M.slice F Finset.univ 2).card ≤
      (M.slice F Finset.univ 1).card +
        (((M.slice F Finset.univ 2).powersetCard 2).filter (fun e => meetOfPair e = F)).card := by
  let L := M.slice F Finset.univ 2
  let V := M.slice F Finset.univ 1
  let E := (L.powersetCard 2).filter (fun e => meetOfPair e = F)
  have hEne : ∀ e ∈ E, e.Nonempty := by
    intro e he
    have hc : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨I, hIL, hcardI, hnoE⟩ := exists_indep_subset_of_edges L E hEne
  have hI_le_V : I.card ≤ V.card := by
    have hdegI : ∀ H : {H // H ∈ I},
        2 ≤ (Finset.univ.filter (fun P : {P // P ∈ V} => P.1 ⊆ H.1)).card := by
      intro H
      have hh := (M.mem_slice_iff).mp (hIL H.2)
      have h2 := M.card_slice_one_ge_two hF hh.1 hh.2.1 (by omega)
      have hsub : M.slice F H.1 1 ⊆
          (Finset.univ.filter (fun P : {P // P ∈ V} => P.1 ⊆ H.1)).image Subtype.val := by
        intro P hP
        have hp := (M.mem_slice_iff).mp hP
        have hPV : P ∈ V := (M.mem_slice_iff).mpr ⟨hp.1, hp.2.1, Finset.subset_univ _, hp.2.2.2⟩
        exact Finset.mem_image.mpr ⟨⟨P, hPV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1⟩, rfl⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
      omega
    have hpairI : ∀ H₁ H₂ : {H // H ∈ I}, H₁ ≠ H₂ →
        (Finset.univ.filter (fun P : {P // P ∈ V} => P.1 ⊆ H₁.1 ∧ P.1 ⊆ H₂.1)).card = 1 := by
      intro H₁ H₂ hne
      have hh1 := (M.mem_slice_iff).mp (hIL H₁.2)
      have hh2 := (M.mem_slice_iff).mp (hIL H₂.2)
      have hne_val : H₁.1 ≠ H₂.1 := fun h => hne (Subtype.ext h)
      have hFsub : F ⊆ H₁.1 ∩ H₂.1 := Finset.subset_inter hh1.2.1 hh2.2.1
      have hneF : H₁.1 ∩ H₂.1 ≠ F := by
        intro heq
        have he_mem : ({H₁.1, H₂.1} : Finset (Finset α)) ∈ E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne_val⟩, ?_⟩
          · intro H hH
            rcases Finset.mem_insert.mp hH with rfl | hH
            · exact hIL H₁.2
            · rw [Finset.mem_singleton.mp hH]; exact hIL H₂.2
          · rw [meetOfPair_pair, heq]
        have he_sub : ({H₁.1, H₂.1} : Finset (Finset α)) ⊆ I := by
          intro H hH
          rcases Finset.mem_insert.mp hH with rfl | hH
          · exact H₁.2
          · rw [Finset.mem_singleton.mp hH]; exact H₂.2
        exact hnoE _ he_mem he_sub
      have hflat : M.IsFlat (H₁.1 ∩ H₂.1) := M.isFlat_inter hh1.1 hh2.1
      have hlt_bot : M.rk F < M.rk (H₁.1 ∩ H₂.1) :=
        M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hFsub, hneF.symm⟩)
      have hne_top : H₁.1 ∩ H₂.1 ≠ H₁.1 := by
        intro heq
        have hsub12 : H₁.1 ⊆ H₂.1 := by rw [← heq]; exact Finset.inter_subset_right
        exact hne_val (M.eq_of_subset_of_rk_eq hh1.1 hsub12 (by omega))
      have hlt_top : M.rk (H₁.1 ∩ H₂.1) < M.rk H₁.1 :=
        M.rk_lt_of_ssubset hflat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_top⟩)
      have hP0_mem : H₁.1 ∩ H₂.1 ∈ V :=
        (M.mem_slice_iff).mpr ⟨hflat, hFsub, Finset.subset_univ _, by omega⟩
      have heq_sing :
          Finset.univ.filter (fun P : {P // P ∈ V} => P.1 ⊆ H₁.1 ∧ P.1 ⊆ H₂.1) =
            {⟨H₁.1 ∩ H₂.1, hP0_mem⟩} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          have hp := (M.mem_slice_iff).mp P.2
          have hP0_rk : M.rk (H₁.1 ∩ H₂.1) = M.rk F + 1 := ((M.mem_slice_iff).mp hP0_mem).2.2.2
          have hsub : P.1 ⊆ H₁.1 ∩ H₂.1 := Finset.subset_inter h1 h2
          exact Subtype.ext (M.eq_of_subset_of_rk_eq hp.1 hsub (by rw [hp.2.2.2, hP0_rk]))
        · rintro rfl
          exact ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
      rw [heq_sing, Finset.card_singleton]
    have h := card_le_of_pair_unique (fun (H : {H // H ∈ I}) (P : {P // P ∈ V}) => P.1 ⊆ H.1)
      hdegI hpairI
    simpa [Fintype.card_coe] using h
  exact le_trans hcardI (Nat.add_le_add_right hI_le_V E.card)

end ZmRank5RealRoots.FinMatroid
