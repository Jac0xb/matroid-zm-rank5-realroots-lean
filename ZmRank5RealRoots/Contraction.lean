module

public import ZmRank5RealRoots.Palindromic

/-!
# Flat-Contraction Simplification `M.contractFlat F` and Global Simplification `M.simplify`

Given any finite matroid `M : FinMatroid α` and any flat `F` of `M`, defines the simple matroid
`M.contractFlat F` on the subtype `CoverAtom M F := {P // P ∈ M.slice F Finset.univ 1}` of
rank-`(rk F + 1)` flats covering `F`, with rank function
`rk(S) = M.rk (F ∪ ⋃_{P ∈ S} P) - M.rk F`.

This single unified construction yields both:
1. `M.simplify := M.contractFlat M.botFlat`: proves `IsSimple`, `rank = M.rank`,
   `zPoly = M.zPoly`, `IsConnected` preservation (for `rank ≥ 2`), and `IsRank4DoubleUniform`
   equivalence — reducing all rank-4 theorems to simple matroids in two lines.
2. `M.contractFlat {p}` for a point `p` in a simple rank-4 matroid `M`: yields `si(M / p)` as a
   simple rank-3 `FinMatroid` whose points/lines/disjoint-line-pairs match the lines/hyperplanes/
   `{p}`-intersecting hyperplane pairs of `M` through `p`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number `p₁(N)` of unordered pairs of disjoint lines (rank-2 flats) in a matroid `N`. -/
noncomputable def disjointLinePairs (N : FinMatroid α) : ℕ := by
  classical
  exact (((N.flats.filter (fun L => N.rk L = 2)).powersetCard 2).filter
    (fun e => ∀ x : α, ¬ ∀ L ∈ e, x ∈ L)).card

/-- A rank-4 matroid `M` has simplification isomorphic to `U_{2, a} ⊕ U_{2, a}` (for some `a ≥ 2`)
iff `Finset.univ` is the union of two rank-2 flats `L₁, L₂` meeting only at `M.botFlat` and
containing the same number of rank-1 flats (points of the simplification). -/
noncomputable def IsRank4DoubleUniform (M : FinMatroid α) : Prop :=
  ∃ L₁ L₂ : Finset α,
    M.IsFlat L₁ ∧ M.IsFlat L₂ ∧
    M.rk L₁ = 2 ∧ M.rk L₂ = 2 ∧
    L₁ ∩ L₂ = M.botFlat ∧ L₁ ∪ L₂ = Finset.univ ∧
    (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L₁)).card =
      (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ L₂)).card


/-- The type of flats covering `F` (`rk P = rk F + 1`, `F ⊆ P`). -/
abbrev CoverAtom (M : FinMatroid α) (F : Finset α) :=
  {P : Finset α // P ∈ M.slice F Finset.univ 1}

/-- Lift a set `S` of covering flats above `F` to the subset `F ∪ ⋃_{P ∈ S} P` of `α`. -/
noncomputable def liftCover (M : FinMatroid α) (F : Finset α)
    (S : Finset (CoverAtom M F)) : Finset α :=
  F ∪ S.biUnion Subtype.val

/-- Map a subset `G ⊆ α` to the set of covering flats above `F` contained in `G`. -/
noncomputable def flatToCover (M : FinMatroid α) (F : Finset α) (G : Finset α) :
    Finset (CoverAtom M F) :=
  Finset.univ.filter (fun P : CoverAtom M F => P.1 ⊆ G)

lemma coverAtom_inter_eq (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F)
    {P₁ P₂ : CoverAtom M F} (hne : P₁ ≠ P₂) :
    P₁.1 ∩ P₂.1 = F := by
  have h1 := (M.mem_slice_iff).mp P₁.2
  have h2 := (M.mem_slice_iff).mp P₂.2
  have hFsub : F ⊆ P₁.1 ∩ P₂.1 := Finset.subset_inter h1.2.1 h2.2.1
  have hflat : M.IsFlat (P₁.1 ∩ P₂.1) := M.isFlat_inter h1.1 h2.1
  have hne1 : P₁.1 ∩ P₂.1 ≠ P₁.1 := by
    intro heq
    have hsub12 : P₁.1 ⊆ P₂.1 := by rw [← heq]; exact Finset.inter_subset_right
    exact hne (Subtype.ext (M.eq_of_subset_of_rk_eq h1.1 hsub12 (by omega)))
  have hlt : M.rk (P₁.1 ∩ P₂.1) < M.rk P₁.1 :=
    M.rk_lt_of_ssubset hflat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
  have hge : M.rk F ≤ M.rk (P₁.1 ∩ P₂.1) := M.rk_mono hFsub
  exact (M.eq_of_subset_of_rk_eq hF hFsub (by omega)).symm

lemma subset_liftCover (M : FinMatroid α) (F : Finset α) (S : Finset (CoverAtom M F)) :
    F ⊆ M.liftCover F S := Finset.subset_union_left

lemma liftCover_empty (M : FinMatroid α) (F : Finset α) :
    M.liftCover F ∅ = F := by
  simp [liftCover]

lemma liftCover_mono (M : FinMatroid α) (F : Finset α) {S₁ S₂ : Finset (CoverAtom M F)}
    (h : S₁ ⊆ S₂) : M.liftCover F S₁ ⊆ M.liftCover F S₂ :=
  Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ h)

lemma liftCover_union (M : FinMatroid α) (F : Finset α)
    (S₁ S₂ : Finset (CoverAtom M F)) :
    M.liftCover F (S₁ ∪ S₂) = M.liftCover F S₁ ∪ M.liftCover F S₂ := by
  ext x
  simp only [liftCover, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨a, h1 | h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, h1, h3⟩)
    · exact Or.inr (Or.inr ⟨a, h2, h3⟩)
  · rintro ((h | ⟨a, h1, h3⟩) | (h | ⟨a, h2, h3⟩))
    · exact Or.inl h
    · exact Or.inr ⟨a, Or.inl h1, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, Or.inr h2, h3⟩

lemma liftCover_inter (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F)
    (S₁ S₂ : Finset (CoverAtom M F)) :
    M.liftCover F (S₁ ∩ S₂) = M.liftCover F S₁ ∩ M.liftCover F S₂ := by
  ext x
  simp only [liftCover, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro (hxF | ⟨P, hP, hxP⟩)
    · exact ⟨Or.inl hxF, Or.inl hxF⟩
    · exact ⟨Or.inr ⟨P, hP.1, hxP⟩, Or.inr ⟨P, hP.2, hxP⟩⟩
  · rintro ⟨hxF | ⟨P₁, hP₁, hx1⟩, hxF' | ⟨P₂, hP₂, hx2⟩⟩
    · exact Or.inl hxF
    · exact Or.inl hxF
    · exact Or.inl hxF'
    · by_cases heq : P₁ = P₂
      · subst heq
        exact Or.inr ⟨P₁, ⟨hP₁, hP₂⟩, hx1⟩
      · have hxinter : x ∈ P₁.1 ∩ P₂.1 := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [M.coverAtom_inter_eq hF heq] at hxinter
        exact Or.inl hxinter

lemma liftCover_insert (M : FinMatroid α) (F : Finset α)
    (P : CoverAtom M F) (S : Finset (CoverAtom M F)) :
    M.liftCover F (insert P S) = P.1 ∪ M.liftCover F S := by
  unfold liftCover
  rw [Finset.biUnion_insert]
  ext x; simp [or_left_comm]

lemma liftCover_singleton (M : FinMatroid α) (F : Finset α) (P : CoverAtom M F) :
    M.liftCover F {P} = P.1 := by
  have hP := (M.mem_slice_iff).mp P.2
  unfold liftCover
  rw [Finset.singleton_biUnion, Finset.union_eq_right.mpr hP.2.1]

lemma liftCover_flatToCover (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    M.liftCover F (M.flatToCover F G) = G := by
  ext x
  simp only [liftCover, flatToCover, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (hxF | ⟨P, hPG, hxP⟩)
    · exact hFG hxF
    · exact hPG hxP
  · intro hxG
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · right
      let P := M.cl (insert x F)
      have hPmem : P ∈ M.slice F Finset.univ 1 := (M.mem_slice_iff).mpr
        ⟨M.isFlat_cl _, (Finset.subset_insert x F).trans (M.subset_cl _),
         Finset.subset_univ _, M.rk_cl_insert_eq_succ hF hxF⟩
      refine ⟨⟨P, hPmem⟩, M.cl_subset_of_isFlat hG (Finset.insert_subset hxG hFG),
        M.subset_cl _ (Finset.mem_insert_self x F)⟩

lemma liftCover_univ (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.liftCover F Finset.univ = Finset.univ := by
  have h : M.flatToCover F Finset.univ = Finset.univ := by
    ext P; simp [flatToCover]
  rw [← h]
  exact M.liftCover_flatToCover hF M.isFlat_univ (Finset.subset_univ F)

private lemma rk_liftCover_le (M : FinMatroid α) {F : Finset α} (_hF : M.IsFlat F) :
    ∀ S : Finset (CoverAtom M F), M.rk (M.liftCover F S) ≤ M.rk F + S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp [liftCover_empty]
  | @insert P S hPS ih =>
    rw [liftCover_insert, Finset.card_insert_of_notMem hPS]
    have hP := (M.mem_slice_iff).mp P.2
    have hsub := M.rk_submod P.1 (M.liftCover F S)
    have hFinter : F ⊆ P.1 ∩ M.liftCover F S :=
      Finset.subset_inter hP.2.1 (M.subset_liftCover F S)
    have hge : M.rk F ≤ M.rk (P.1 ∩ M.liftCover F S) := M.rk_mono hFinter
    omega

/-- The simplified contraction `si(M / F)` on the covering flats `CoverAtom M F`. -/
noncomputable def contractFlat (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    FinMatroid (CoverAtom M F) where
  rk S := M.rk (M.liftCover F S) - M.rk F
  rk_le_card S := by
    have h := M.rk_liftCover_le hF S
    omega
  rk_mono A B hAB := Nat.sub_le_sub_right (M.rk_mono (M.liftCover_mono F hAB)) _
  rk_submod A B := by
    have hA : M.rk F ≤ M.rk (M.liftCover F A) := M.rk_mono (M.subset_liftCover F A)
    have hB : M.rk F ≤ M.rk (M.liftCover F B) := M.rk_mono (M.subset_liftCover F B)
    have hU : M.rk F ≤ M.rk (M.liftCover F (A ∪ B)) := M.rk_mono (M.subset_liftCover F _)
    have hI : M.rk F ≤ M.rk (M.liftCover F (A ∩ B)) := M.rk_mono (M.subset_liftCover F _)
    have hsub := M.rk_submod (M.liftCover F A) (M.liftCover F B)
    rw [M.liftCover_union] at hU ⊢
    rw [M.liftCover_inter hF] at hI ⊢
    omega

lemma contractFlat_rk (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F)
    (S : Finset (CoverAtom M F)) :
    (M.contractFlat hF).rk S = M.rk (M.liftCover F S) - M.rk F := rfl

lemma contractFlat_rank (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    (M.contractFlat hF).rank = M.rank - M.rk F := by
  unfold rank
  rw [contractFlat_rk, M.liftCover_univ hF]

lemma contractFlat_isSimple (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    (M.contractFlat hF).IsSimple := by
  intro S hScard
  rcases Nat.le_iff_lt_or_eq.mp hScard with hlt | heq2
  · rcases Nat.lt_succ_iff.mp hlt with hle1
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0; simp [contractFlat_rk, liftCover_empty]
    · have h1 : S.card = 1 := by omega
      obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp h1
      rw [contractFlat_rk, liftCover_singleton, ((M.mem_slice_iff).mp P.2).2.2.2]
      simp
  · obtain ⟨P₁, P₂, hne, rfl⟩ := Finset.card_eq_two.mp heq2
    rw [Finset.card_pair hne, contractFlat_rk]
    have hle : M.rk (M.liftCover F {P₁, P₂}) - M.rk F ≤ 2 := by
      have := (M.contractFlat hF).rk_le_card {P₁, P₂}
      simpa [contractFlat_rk, Finset.card_pair hne] using this
    have hP1 := (M.mem_slice_iff).mp P₁.2
    have hP2 := (M.mem_slice_iff).mp P₂.2
    have hnot : ¬ (P₂.1 ⊆ P₁.1) := by
      intro hsub
      exact hne (Subtype.ext (M.eq_of_subset_of_rk_eq hP2.1 hsub (by omega)).symm)
    obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot
    have hlt1 : M.rk P₁.1 < M.rk (insert x P₁.1) := hP1.1 x hx1
    have hsub1 : insert x P₁.1 ⊆ M.liftCover F {P₁, P₂} := by
      intro y hy
      rw [liftCover_insert, liftCover_singleton, Finset.mem_union]
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact Or.inr hx2
      · exact Or.inl hy1
    have hge2 : M.rk (insert x P₁.1) ≤ M.rk (M.liftCover F {P₁, P₂}) := M.rk_mono hsub1
    omega

lemma flatToCover_liftCover_of_isFlat (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F)
    {S : Finset (CoverAtom M F)} (hS : (M.contractFlat hF).IsFlat S) :
    M.flatToCover F (M.liftCover F S) = S := by
  ext P
  simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hPsub
    by_contra hPS
    have hlt := hS P hPS
    rw [contractFlat_rk, contractFlat_rk, liftCover_insert,
      Finset.union_eq_right.mpr hPsub] at hlt
    omega
  · intro hPS x hx
    exact Finset.mem_union_right F (Finset.mem_biUnion.mpr ⟨P, hPS, hx⟩)

lemma isFlat_liftCover_of_isFlat (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F)
    {S : Finset (CoverAtom M F)} (hS : (M.contractFlat hF).IsFlat S) :
    M.IsFlat (M.liftCover F S) := by
  intro x hx
  have hxF : x ∉ F := fun hxF => hx (M.subset_liftCover F S hxF)
  let Pval := M.cl (insert x F)
  have hPmem : Pval ∈ M.slice F Finset.univ 1 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, (Finset.subset_insert x F).trans (M.subset_cl _),
     Finset.subset_univ _, M.rk_cl_insert_eq_succ hF hxF⟩
  let P : CoverAtom M F := ⟨Pval, hPmem⟩
  have hPS : P ∉ S := by
    intro hmem
    exact hx (Finset.mem_union_right F (Finset.mem_biUnion.mpr
      ⟨P, hmem, M.subset_cl _ (Finset.mem_insert_self x F)⟩))
  have hlt := hS P hPS
  rw [contractFlat_rk, contractFlat_rk, liftCover_insert] at hlt
  have hPsub : P.1 ⊆ M.cl (insert x (M.liftCover F S)) :=
    M.cl_subset_of_isFlat (M.isFlat_cl _)
      (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x _))
        ((M.subset_liftCover F S).trans ((Finset.subset_insert x _).trans (M.subset_cl _))))
  have hunion_sub : P.1 ∪ M.liftCover F S ⊆ M.cl (insert x (M.liftCover F S)) :=
    Finset.union_subset hPsub ((Finset.subset_insert x _).trans (M.subset_cl _))
  have hrk_le : M.rk (P.1 ∪ M.liftCover F S) ≤ M.rk (insert x (M.liftCover F S)) := by
    rw [← M.rk_cl (insert x (M.liftCover F S))]
    exact M.rk_mono hunion_sub
  omega

lemma isFlat_flatToCover_of_isFlat (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    (M.contractFlat hF).IsFlat (M.flatToCover F G) := by
  intro P hP
  simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP
  obtain ⟨x, hxP, hxG⟩ := Finset.not_subset.mp hP
  rw [contractFlat_rk, contractFlat_rk, liftCover_insert, M.liftCover_flatToCover hF hG hFG]
  have hlt : M.rk G < M.rk (insert x G) := hG x hxG
  have hsub : insert x G ⊆ P.1 ∪ G := Finset.insert_subset (Finset.mem_union_left G hxP) Finset.subset_union_right
  have hle := M.rk_mono hsub
  have hFG_rk : M.rk F ≤ M.rk G := M.rk_mono hFG
  omega

lemma contractFlat_interval_bij (M : FinMatroid α) {F G₁ G₂ : Finset α}
    (hF : M.IsFlat F) (hG₁ : M.IsFlat G₁) (hG₂ : M.IsFlat G₂)
    (hFG₁ : F ⊆ G₁) (h12 : G₁ ⊆ G₂) :
    ((M.contractFlat hF).interval (M.flatToCover F G₁) (M.flatToCover F G₂)).image (M.liftCover F) =
      M.interval G₁ G₂ := by
  ext H
  simp only [Finset.mem_image, mem_interval_iff]
  constructor
  · rintro ⟨S, ⟨hS, h1S, hS2⟩, rfl⟩
    refine ⟨M.isFlat_liftCover_of_isFlat hF hS, ?_, ?_⟩
    · rw [← M.liftCover_flatToCover hF hG₁ hFG₁]; exact M.liftCover_mono F h1S
    · rw [← M.liftCover_flatToCover hF hG₂ (hFG₁.trans h12)]; exact M.liftCover_mono F hS2
  · rintro ⟨hH, h1H, hH2⟩
    refine ⟨M.flatToCover F H, ⟨M.isFlat_flatToCover_of_isFlat hF hH (hFG₁.trans h1H), ?_, ?_⟩,
      M.liftCover_flatToCover hF hH (hFG₁.trans h1H)⟩
    · intro P hP
      simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact hP.trans h1H
    · intro P hP
      simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact hP.trans hH2

lemma contractFlat_slice_card (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) (k : ℕ) :
    ((M.contractFlat hF).flats.filter (fun S => (M.contractFlat hF).rk S = k)).card =
      (M.slice F Finset.univ k).card := by
  refine Finset.card_bij (fun S _ => M.liftCover F S) ?_ ?_ ?_
  · intro S hS
    have hS1 : (M.contractFlat hF).IsFlat S :=
      (M.contractFlat hF).mem_flats_iff.mp (Finset.mem_filter.mp hS).1
    have hS2 : M.rk (M.liftCover F S) - M.rk F = k := (Finset.mem_filter.mp hS).2
    have hge : M.rk F ≤ M.rk (M.liftCover F S) := M.rk_mono (M.subset_liftCover F S)
    exact (M.mem_slice_iff).mpr ⟨M.isFlat_liftCover_of_isFlat hF hS1,
      M.subset_liftCover F S, Finset.subset_univ _, by omega⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := (M.contractFlat hF).mem_flats_iff.mp (Finset.mem_filter.mp hS₁).1
    have h2 := (M.contractFlat hF).mem_flats_iff.mp (Finset.mem_filter.mp hS₂).1
    rw [← M.flatToCover_liftCover_of_isFlat hF h1, ← M.flatToCover_liftCover_of_isFlat hF h2, heq]
  · intro H hH
    have hh := (M.mem_slice_iff).mp hH
    refine ⟨M.flatToCover F H, ?_, M.liftCover_flatToCover hF hh.1 hh.2.1⟩
    refine Finset.mem_filter.mpr ⟨(M.contractFlat hF).mem_flats_iff.mpr
      (M.isFlat_flatToCover_of_isFlat hF hh.1 hh.2.1), ?_⟩
    rw [contractFlat_rk, M.liftCover_flatToCover hF hh.1 hh.2.1]
    omega

/-! ### Global Simplification `M.simplify := M.contractFlat M.isFlat_botFlat` -/

/-- The simplification `si(M)` of an arbitrary finite matroid `M`, built on its rank-1 flats. -/
noncomputable def simplify (M : FinMatroid α) : FinMatroid (CoverAtom M M.botFlat) :=
  M.contractFlat M.isFlat_botFlat

lemma simplify_rk_eq (M : FinMatroid α) (S : Finset (CoverAtom M M.botFlat)) :
    M.simplify.rk S = M.rk (M.liftCover M.botFlat S) := by
  change M.rk (M.liftCover M.botFlat S) - M.rk M.botFlat = _
  rw [M.rk_botFlat, Nat.sub_zero]

lemma simplify_isSimple (M : FinMatroid α) : M.simplify.IsSimple :=
  M.contractFlat_isSimple M.isFlat_botFlat

lemma simplify_rank (M : FinMatroid α) : M.simplify.rank = M.rank := by
  unfold simplify
  rw [M.contractFlat_rank M.isFlat_botFlat, M.rk_botFlat, Nat.sub_zero]

private lemma contractFlat_mu_aux (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    ∀ (d : ℕ) {G₁ G₂ : Finset α}, M.IsFlat G₁ → M.IsFlat G₂ → F ⊆ G₁ → G₁ ⊆ G₂ →
      M.rk G₂ - M.rk G₁ = d →
      (M.contractFlat hF).mu (M.flatToCover F G₁) (M.flatToCover F G₂) = M.mu G₁ G₂
  | 0, G₁, G₂, h1, _, hF1, h12, hd => by
    have heq : G₁ = G₂ := M.eq_of_subset_of_rk_eq h1 h12 (by have := M.rk_mono h12; omega)
    subst heq
    rw [(M.contractFlat hF).mu_self (M.isFlat_flatToCover_of_isFlat hF h1 hF1), M.mu_self h1]
  | d + 1, G₁, G₂, h1, h2, hF1, h12, hd => by
    have hlt : G₁ ⊂ G₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h12, fun h => by subst h; omega⟩
    have hS1 := M.isFlat_flatToCover_of_isFlat hF h1 hF1
    have hS2 := M.isFlat_flatToCover_of_isFlat hF h2 (hF1.trans h12)
    have hS12 : M.flatToCover F G₁ ⊂ M.flatToCover F G₂ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun P hP => ?_, fun heq => ?_⟩
      · simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        exact hP.trans h12
      · have hG := congrArg (M.liftCover F) heq
        rw [M.liftCover_flatToCover hF h1 hF1, M.liftCover_flatToCover hF h2 (hF1.trans h12)] at hG
        exact hlt.ne hG
    rw [(M.contractFlat hF).mu_of_lt hS1 hS2 hS12, M.mu_of_lt h1 h2 hlt]
    congr 1
    refine Finset.sum_bij (fun S _ => M.liftCover F S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_erase, mem_interval_iff] at hS ⊢
      have hsub1 : G₁ ⊆ M.liftCover F S := by
        rw [← M.liftCover_flatToCover hF h1 hF1]; exact M.liftCover_mono F hS.2.2.1
      have hsub2 : M.liftCover F S ⊆ G₂ := by
        rw [← M.liftCover_flatToCover hF h2 (hF1.trans h12)]; exact M.liftCover_mono F hS.2.2.2
      refine ⟨fun heq => hS.1 ?_, M.isFlat_liftCover_of_isFlat hF hS.2.1, hsub1, hsub2⟩
      rw [← M.flatToCover_liftCover_of_isFlat hF hS.2.1, heq]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1' := ((M.contractFlat hF).mem_interval_iff.mp (Finset.mem_erase.mp hS₁).2).1
      have h2' := ((M.contractFlat hF).mem_interval_iff.mp (Finset.mem_erase.mp hS₂).2).1
      rw [← M.flatToCover_liftCover_of_isFlat hF h1', ← M.flatToCover_liftCover_of_isFlat hF h2', heq]
    · intro H hH
      rw [Finset.mem_erase, mem_interval_iff] at hH
      refine ⟨M.flatToCover F H, ?_, M.liftCover_flatToCover hF hH.2.1 (hF1.trans hH.2.2.1)⟩
      rw [Finset.mem_erase, mem_interval_iff]
      refine ⟨fun heq => hH.1 ?_, M.isFlat_flatToCover_of_isFlat hF hH.2.1 (hF1.trans hH.2.2.1),
        fun P hP => by simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.trans hH.2.2.1,
        fun P hP => by simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.trans hH.2.2.2⟩
      have := congrArg (M.liftCover F) heq
      rwa [M.liftCover_flatToCover hF hH.2.1 (hF1.trans hH.2.2.1),
        M.liftCover_flatToCover hF h2 (hF1.trans h12)] at this
    · intro S hS
      rw [Finset.mem_erase, mem_interval_iff] at hS
      have hH := M.isFlat_liftCover_of_isFlat hF hS.2.1
      have hsub1 : G₁ ⊆ M.liftCover F S := by
        rw [← M.liftCover_flatToCover hF h1 hF1]; exact M.liftCover_mono F hS.2.2.1
      have hsub2 : M.liftCover F S ⊆ G₂ := by
        rw [← M.liftCover_flatToCover hF h2 (hF1.trans h12)]; exact M.liftCover_mono F hS.2.2.2
      have hne2 : M.liftCover F S ≠ G₂ := fun heq => hS.1 (by
        rw [← M.flatToCover_liftCover_of_isFlat hF hS.2.1, heq])
      have hlt2 : M.rk (M.liftCover F S) < M.rk G₂ :=
        M.rk_lt_of_ssubset hH (Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne2⟩)
      have hge1 : M.rk G₁ ≤ M.rk (M.liftCover F S) := M.rk_mono hsub1
      have hdec : M.rk (M.liftCover F S) - M.rk G₁ < d + 1 := by omega
      have hih := M.contractFlat_mu_aux hF (M.rk (M.liftCover F S) - M.rk G₁) h1 hH hF1 hsub1 rfl
      rwa [M.flatToCover_liftCover_of_isFlat hF hS.2.1] at hih
termination_by d _ _ _ _ _ _ _ => d
decreasing_by omega

lemma contractFlat_charPoly (M : FinMatroid α) {F G₁ G₂ : Finset α}
    (hF : M.IsFlat F) (h1 : M.IsFlat G₁) (h2 : M.IsFlat G₂) (hF1 : F ⊆ G₁) (h12 : G₁ ⊆ G₂) :
    (M.contractFlat hF).charPoly (M.flatToCover F G₁) (M.flatToCover F G₂) = M.charPoly G₁ G₂ := by
  unfold charPoly
  refine Finset.sum_bij (fun S _ => M.liftCover F S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_interval_iff] at hS ⊢
    refine ⟨M.isFlat_liftCover_of_isFlat hF hS.1, ?_, ?_⟩
    · rw [← M.liftCover_flatToCover hF h1 hF1]; exact M.liftCover_mono F hS.2.1
    · rw [← M.liftCover_flatToCover hF h2 (hF1.trans h12)]; exact M.liftCover_mono F hS.2.2
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1' := ((M.contractFlat hF).mem_interval_iff.mp hS₁).1
    have h2' := ((M.contractFlat hF).mem_interval_iff.mp hS₂).1
    rw [← M.flatToCover_liftCover_of_isFlat hF h1', ← M.flatToCover_liftCover_of_isFlat hF h2', heq]
  · intro H hH
    rw [mem_interval_iff] at hH
    refine ⟨M.flatToCover F H, ?_, M.liftCover_flatToCover hF hH.1 (hF1.trans hH.2.1)⟩
    rw [mem_interval_iff]
    refine ⟨M.isFlat_flatToCover_of_isFlat hF hH.1 (hF1.trans hH.2.1),
      fun P hP => by simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.trans hH.2.1,
      fun P hP => by simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.trans hH.2.2⟩
  · intro S hS
    rw [mem_interval_iff] at hS
    have hH := M.isFlat_liftCover_of_isFlat hF hS.1
    have hsub1 : G₁ ⊆ M.liftCover F S := by
      rw [← M.liftCover_flatToCover hF h1 hF1]; exact M.liftCover_mono F hS.2.1
    have hsub2 : M.liftCover F S ⊆ G₂ := by
      rw [← M.liftCover_flatToCover hF h2 (hF1.trans h12)]; exact M.liftCover_mono F hS.2.2
    have hmu := M.contractFlat_mu_aux hF (M.rk (M.liftCover F S) - M.rk G₁) h1 hH hF1 hsub1 rfl
    rw [M.flatToCover_liftCover_of_isFlat hF hS.1] at hmu
    rw [hmu, contractFlat_rk, contractFlat_rk, M.liftCover_flatToCover hF h2 (hF1.trans h12)]
    have hF_le_H : M.rk F ≤ M.rk (M.liftCover F S) := M.rk_mono (M.subset_liftCover F S)
    have hH_le_2 : M.rk (M.liftCover F S) ≤ M.rk G₂ := M.rk_mono hsub2
    rw [show M.rk G₂ - M.rk F - (M.rk (M.liftCover F S) - M.rk F) = M.rk G₂ - M.rk (M.liftCover F S) by omega]

private lemma contractFlat_klPoly_aux (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    ∀ (d : ℕ) {G₁ G₂ : Finset α}, M.IsFlat G₁ → M.IsFlat G₂ → F ⊆ G₁ → G₁ ⊆ G₂ →
      M.rk G₂ - M.rk G₁ = d →
      (M.contractFlat hF).klPoly (M.flatToCover F G₁) (M.flatToCover F G₂) = M.klPoly G₁ G₂
  | 0, G₁, G₂, h1, _, hF1, h12, hd => by
    have heq : G₁ = G₂ := M.eq_of_subset_of_rk_eq h1 h12 (by have := M.rk_mono h12; omega)
    subst heq
    rw [(M.contractFlat hF).klPoly_self (M.isFlat_flatToCover_of_isFlat hF h1 hF1), M.klPoly_self h1]
  | d + 1, G₁, G₂, h1, h2, hF1, h12, hd => by
    have hlt : G₁ ⊂ G₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h12, fun h => by subst h; omega⟩
    have hS1 := M.isFlat_flatToCover_of_isFlat hF h1 hF1
    have hS2 := M.isFlat_flatToCover_of_isFlat hF h2 (hF1.trans h12)
    have hS12 : M.flatToCover F G₁ ⊂ M.flatToCover F G₂ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun P hP => ?_, fun heq => ?_⟩
      · simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        exact hP.trans h12
      · have hG := congrArg (M.liftCover F) heq
        rw [M.liftCover_flatToCover hF h1 hF1, M.liftCover_flatToCover hF h2 (hF1.trans h12)] at hG
        exact hlt.ne hG
    rw [(M.contractFlat hF).klPoly_of_lt hS1 hS2 hS12, M.klPoly_of_lt h1 h2 hlt]
    have hrk_diff : (M.contractFlat hF).rk (M.flatToCover F G₂) -
        (M.contractFlat hF).rk (M.flatToCover F G₁) = M.rk G₂ - M.rk G₁ := by
      rw [contractFlat_rk, contractFlat_rk, M.liftCover_flatToCover hF h1 hF1,
        M.liftCover_flatToCover hF h2 (hF1.trans h12)]
      have := M.rk_mono hF1
      have := M.rk_mono h12
      omega
    rw [hrk_diff]
    congr 2
    refine Finset.sum_bij (fun S _ => M.liftCover F S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_erase, mem_interval_iff] at hS ⊢
      have hsub1 : G₁ ⊆ M.liftCover F S := by
        rw [← M.liftCover_flatToCover hF h1 hF1]; exact M.liftCover_mono F hS.2.2.1
      have hsub2 : M.liftCover F S ⊆ G₂ := by
        rw [← M.liftCover_flatToCover hF h2 (hF1.trans h12)]; exact M.liftCover_mono F hS.2.2.2
      refine ⟨fun heq => hS.1 ?_, M.isFlat_liftCover_of_isFlat hF hS.2.1, hsub1, hsub2⟩
      rw [← M.flatToCover_liftCover_of_isFlat hF hS.2.1, heq]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1' := ((M.contractFlat hF).mem_interval_iff.mp (Finset.mem_erase.mp hS₁).2).1
      have h2' := ((M.contractFlat hF).mem_interval_iff.mp (Finset.mem_erase.mp hS₂).2).1
      rw [← M.flatToCover_liftCover_of_isFlat hF h1', ← M.flatToCover_liftCover_of_isFlat hF h2', heq]
    · intro H hH
      rw [Finset.mem_erase, mem_interval_iff] at hH
      refine ⟨M.flatToCover F H, ?_, M.liftCover_flatToCover hF hH.2.1 (hF1.trans hH.2.2.1)⟩
      rw [Finset.mem_erase, mem_interval_iff]
      refine ⟨fun heq => hH.1 ?_, M.isFlat_flatToCover_of_isFlat hF hH.2.1 (hF1.trans hH.2.2.1),
        fun P hP => by simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.trans hH.2.2.1,
        fun P hP => by simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.trans hH.2.2.2⟩
      have := congrArg (M.liftCover F) heq
      rwa [M.liftCover_flatToCover hF hH.2.1 (hF1.trans hH.2.2.1),
        M.liftCover_flatToCover hF h1 hF1] at this
    · intro S hS
      rw [Finset.mem_erase, mem_interval_iff] at hS
      have hH := M.isFlat_liftCover_of_isFlat hF hS.2.1
      have hsub1 : G₁ ⊆ M.liftCover F S := by
        rw [← M.liftCover_flatToCover hF h1 hF1]; exact M.liftCover_mono F hS.2.2.1
      have hsub2 : M.liftCover F S ⊆ G₂ := by
        rw [← M.liftCover_flatToCover hF h2 (hF1.trans h12)]; exact M.liftCover_mono F hS.2.2.2
      have hne1 : G₁ ≠ M.liftCover F S := fun heq => hS.1 (by
        rw [← M.flatToCover_liftCover_of_isFlat hF hS.2.1, ← heq])
      have hlt1 : M.rk G₁ < M.rk (M.liftCover F S) :=
        M.rk_lt_of_ssubset h1 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne1⟩)
      have hle2 : M.rk (M.liftCover F S) ≤ M.rk G₂ := M.rk_mono hsub2
      have hdec : M.rk G₂ - M.rk (M.liftCover F S) < d + 1 := by omega
      have hch := M.contractFlat_charPoly hF h1 hH hF1 hsub1
      have hkl := M.contractFlat_klPoly_aux hF (M.rk G₂ - M.rk (M.liftCover F S)) hH h2 (hF1.trans hsub1) hsub2 rfl
      rw [M.flatToCover_liftCover_of_isFlat hF hS.2.1] at hch hkl
      rw [hch, hkl]
termination_by d _ _ _ _ _ _ _ => d
decreasing_by omega

/-- **Simplification Invariance of `Z_M(t)`:** Every finite matroid `M` has the exact same
`Z`-polynomial as its simplification `M.simplify`. -/
theorem simplify_zPoly (M : FinMatroid α) : M.simplify.zPoly = M.zPoly := by
  unfold zPoly simplify
  have hbot : (M.contractFlat M.isFlat_botFlat).botFlat = ∅ :=
    (M.contractFlat M.isFlat_botFlat).botFlat_eq_empty_of_isSimple (M.contractFlat_isSimple _)
  rw [hbot, (M.contractFlat M.isFlat_botFlat).rk_empty, M.rk_botFlat]
  refine Finset.sum_bij (fun S _ => M.liftCover M.botFlat S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_interval_iff] at hS ⊢
    exact ⟨M.isFlat_liftCover_of_isFlat M.isFlat_botFlat hS.1,
      M.subset_liftCover M.botFlat S, Finset.subset_univ _⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := ((M.contractFlat M.isFlat_botFlat).mem_interval_iff.mp hS₁).1
    have h2 := ((M.contractFlat M.isFlat_botFlat).mem_interval_iff.mp hS₂).1
    rw [← M.flatToCover_liftCover_of_isFlat M.isFlat_botFlat h1,
      ← M.flatToCover_liftCover_of_isFlat M.isFlat_botFlat h2, heq]
  · intro H hH
    rw [mem_interval_iff] at hH
    refine ⟨M.flatToCover M.botFlat H, ?_, M.liftCover_flatToCover M.isFlat_botFlat hH.1 hH.2.1⟩
    rw [mem_interval_iff]
    exact ⟨M.isFlat_flatToCover_of_isFlat M.isFlat_botFlat hH.1 hH.2.1,
      Finset.empty_subset _, Finset.subset_univ _⟩
  · intro S hS
    rw [mem_interval_iff] at hS
    have hH := M.isFlat_liftCover_of_isFlat M.isFlat_botFlat hS.1
    have hkl := M.contractFlat_klPoly_aux M.isFlat_botFlat
      (M.rk Finset.univ - M.rk (M.liftCover M.botFlat S)) hH M.isFlat_univ
      (M.subset_liftCover M.botFlat S) (Finset.subset_univ _) rfl
    have huniv : M.flatToCover M.botFlat Finset.univ = Finset.univ := by
      ext P; simp [flatToCover]
    rw [M.flatToCover_liftCover_of_isFlat M.isFlat_botFlat hS.1, huniv] at hkl
    rw [hkl, contractFlat_rk, M.rk_botFlat, Nat.sub_zero, Nat.sub_zero]

lemma botFlat_eq_empty_of_isConnected (M : FinMatroid α) (hr : 2 ≤ M.rank)
    (hconn : M.IsConnected) : M.botFlat = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hx0 : M.rk {x} = 0 := by simpa [botFlat] using hx
  have hcompl_card : 1 ≤ ({x}ᶜ : Finset α).card := by
    have huniv : 2 ≤ (Finset.univ : Finset α).card := le_trans hr (M.rk_le_card Finset.univ)
    have hcompl : ({x}ᶜ : Finset α).card + ({x} : Finset α).card = (Finset.univ : Finset α).card :=
      Finset.card_compl_add_card {x}
    simp only [Finset.card_singleton] at hcompl
    omega
  have hsep := hconn {x} (by simp) hcompl_card
  have hle : M.rk {x}ᶜ ≤ M.rank := M.rk_mono (Finset.subset_univ _)
  omega

/-- Connectedness transfers from `M` to `M.simplify` whenever `rank M ≥ 2`. -/
theorem simplify_isConnected (M : FinMatroid α) (hr : 2 ≤ M.rank) (hconn : M.IsConnected) :
    M.simplify.IsConnected := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isConnected hr hconn
  intro S hS1 hSc1
  rw [M.simplify_rank]
  let A := M.liftCover M.botFlat S
  let B := M.liftCover M.botFlat Sᶜ
  have hAB_union : A ∪ B = Finset.univ := by
    rw [← M.liftCover_union, Finset.union_compl, M.liftCover_univ M.isFlat_botFlat]
  have hAB_inter : A ∩ B = ∅ := by
    rw [← M.liftCover_inter M.isFlat_botFlat, Finset.inter_compl, M.liftCover_empty, hbot]
  have hB_eq : B = Aᶜ := by
    ext x
    simp only [Finset.mem_compl]
    constructor
    · intro hxB hxA
      have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      rw [hAB_inter] at this
      exact Finset.notMem_empty x this
    · intro hxA
      have : x ∈ A ∪ B := hAB_union ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp this with h | h
      · exact (hxA h).elim
      · exact h
  have hA1 : 1 ≤ A.card := by
    obtain ⟨P, hP⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hPrk : M.rk P.1 = 1 := by have := ((M.mem_slice_iff).mp P.2).2.2.2; rw [M.rk_botFlat] at this; omega
    have hPpos : 0 < P.1.card := by have := M.rk_le_card P.1; omega
    obtain ⟨x, hxP⟩ := Finset.card_pos.mp hPpos
    exact Finset.card_pos.mpr ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)⟩
  have hAc1 : 1 ≤ Aᶜ.card := by
    rw [← hB_eq]
    obtain ⟨P, hP⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    have hPrk : M.rk P.1 = 1 := by have := ((M.mem_slice_iff).mp P.2).2.2.2; rw [M.rk_botFlat] at this; omega
    have hPpos : 0 < P.1.card := by have := M.rk_le_card P.1; omega
    obtain ⟨x, hxP⟩ := Finset.card_pos.mp hPpos
    exact Finset.card_pos.mpr ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)⟩
  have hsep := hconn A hA1 hAc1
  rw [← hB_eq] at hsep
  rw [M.simplify_rk_eq S, M.simplify_rk_eq Sᶜ]
  exact hsep

/-- `IsRank4DoubleUniform` transfers identically between `M` and `M.simplify`. -/
theorem simplify_isRank4DoubleUniform_iff (M : FinMatroid α) :
    M.simplify.IsRank4DoubleUniform ↔ M.IsRank4DoubleUniform := by
  have hbot : M.simplify.botFlat = ∅ := M.simplify.botFlat_eq_empty_of_isSimple M.simplify_isSimple
  have hatom_card : ∀ (S : Finset (CoverAtom M M.botFlat)),
      M.simplify.IsFlat S →
      (M.simplify.flats.filter (fun Q => M.simplify.rk Q = 1 ∧ Q ⊆ S)).card =
        (M.flats.filter (fun P => M.rk P = 1 ∧ P ⊆ M.liftCover M.botFlat S)).card := by
    intro S hS
    refine Finset.card_bij (fun Q _ => M.liftCover M.botFlat Q) ?_ ?_ ?_
    · intro Q hQ
      have hQ1 := M.simplify.mem_flats_iff.mp (Finset.mem_filter.mp hQ).1
      have hQ2 := (Finset.mem_filter.mp hQ).2
      rw [M.simplify_rk_eq Q] at hQ2
      exact Finset.mem_filter.mpr ⟨M.mem_flats_iff.mpr
        (M.isFlat_liftCover_of_isFlat M.isFlat_botFlat hQ1),
        hQ2.1, M.liftCover_mono M.botFlat hQ2.2⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      have h1 := M.simplify.mem_flats_iff.mp (Finset.mem_filter.mp hQ₁).1
      have h2 := M.simplify.mem_flats_iff.mp (Finset.mem_filter.mp hQ₂).1
      rw [← M.flatToCover_liftCover_of_isFlat M.isFlat_botFlat h1,
        ← M.flatToCover_liftCover_of_isFlat M.isFlat_botFlat h2, heq]
    · intro P hP
      simp only [Finset.mem_filter, mem_flats_iff] at hP
      have hbotP : M.botFlat ⊆ P := M.botFlat_subset_of_isFlat hP.1
      refine ⟨M.flatToCover M.botFlat P, ?_, M.liftCover_flatToCover M.isFlat_botFlat hP.1 hbotP⟩
      refine Finset.mem_filter.mpr ⟨M.simplify.mem_flats_iff.mpr
        (M.isFlat_flatToCover_of_isFlat M.isFlat_botFlat hP.1 hbotP), ?_, ?_⟩
      · rw [M.simplify_rk_eq, M.liftCover_flatToCover M.isFlat_botFlat hP.1 hbotP]; exact hP.2.1
      · rw [← M.flatToCover_liftCover_of_isFlat M.isFlat_botFlat hS]
        intro R hR
        simp only [flatToCover, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
        exact hR.trans hP.2.2
  constructor
  · rintro ⟨S₁, S₂, hS₁, hS₂, hrk1, hrk2, hinter, hunion, hcard⟩
    refine ⟨M.liftCover M.botFlat S₁, M.liftCover M.botFlat S₂,
      M.isFlat_liftCover_of_isFlat M.isFlat_botFlat hS₁,
      M.isFlat_liftCover_of_isFlat M.isFlat_botFlat hS₂, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [M.simplify_rk_eq S₁] at hrk1
    · rwa [M.simplify_rk_eq S₂] at hrk2
    · rw [← M.liftCover_inter M.isFlat_botFlat, hinter, hbot, M.liftCover_empty]
    · rw [← M.liftCover_union, hunion, M.liftCover_univ M.isFlat_botFlat]
    · rw [← hatom_card S₁ hS₁, ← hatom_card S₂ hS₂, hcard]
  · rintro ⟨L₁, L₂, hL₁, hL₂, hrk1, hrk2, hinter, hunion, hcard⟩
    have hb1 := M.botFlat_subset_of_isFlat hL₁
    have hb2 := M.botFlat_subset_of_isFlat hL₂
    let S₁ := M.flatToCover M.botFlat L₁
    let S₂ := M.flatToCover M.botFlat L₂
    have hS₁ : M.simplify.IsFlat S₁ := M.isFlat_flatToCover_of_isFlat M.isFlat_botFlat hL₁ hb1
    have hS₂ : M.simplify.IsFlat S₂ := M.isFlat_flatToCover_of_isFlat M.isFlat_botFlat hL₂ hb2
    have hlift1 : M.liftCover M.botFlat S₁ = L₁ := M.liftCover_flatToCover M.isFlat_botFlat hL₁ hb1
    have hlift2 : M.liftCover M.botFlat S₂ = L₂ := M.liftCover_flatToCover M.isFlat_botFlat hL₂ hb2
    refine ⟨S₁, S₂, hS₁, hS₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [M.simplify_rk_eq, hlift1, hrk1]
    · rw [M.simplify_rk_eq, hlift2, hrk2]
    · rw [hbot]
      have h12 : M.liftCover M.botFlat (S₁ ∩ S₂) = M.botFlat := by
        rw [M.liftCover_inter M.isFlat_botFlat, hlift1, hlift2, hinter]
      ext P
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
      intro hP
      have hPsub : P.1 ⊆ M.liftCover M.botFlat (S₁ ∩ S₂) := fun x hx =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, Finset.mem_inter.mpr hP, hx⟩)
      have hPrk := ((M.mem_slice_iff).mp P.2).2.2.2
      have hle := M.rk_mono hPsub
      rw [h12, M.rk_botFlat] at hle
      rw [M.rk_botFlat] at hPrk
      omega
    · ext P
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      have hP := (M.mem_slice_iff).mp P.2
      have hPrk : M.rk P.1 = 1 := by rw [M.rk_botFlat] at hP; omega
      have hnotbot : ¬ (P.1 ⊆ M.botFlat) := fun hsub => by
        have := M.rk_mono hsub; rw [M.rk_botFlat] at this; omega
      obtain ⟨x, hxP, hxbot⟩ := Finset.not_subset.mp hnotbot
      have hxU : x ∈ L₁ ∪ L₂ := hunion ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hxU with hx1 | hx2
      · left
        simp only [S₁, flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
        have hPeq : M.cl (insert x M.botFlat) = P.1 :=
          M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hP.1 (Finset.insert_subset hxP hP.2.1))
            (by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hxbot, M.rk_botFlat, hPrk])
        rw [← hPeq]
        exact M.cl_subset_of_isFlat hL₁ (Finset.insert_subset hx1 hb1)
      · right
        simp only [S₂, flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
        have hPeq : M.cl (insert x M.botFlat) = P.1 :=
          M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hP.1 (Finset.insert_subset hxP hP.2.1))
            (by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hxbot, M.rk_botFlat, hPrk])
        rw [← hPeq]
        exact M.cl_subset_of_isFlat hL₂ (Finset.insert_subset hx2 hb2)
    · rw [hatom_card S₁ hS₁, hatom_card S₂ hS₂, hlift1, hlift2, hcard]

end ZmRank5RealRoots.FinMatroid
