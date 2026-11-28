module

public import ZmRank5RealRoots.Palindromic

/-!
# Lattice-Isomorphism Invariance and Simplification `si(M)` of a `FinMatroid`

Proves:
1. General lattice-of-flats isomorphism invariance (`zPoly_eq_of_flat_iso`): any order- and
   rank-preserving bijection between `M.flats` and `N.flats` preserves `mu`, `charPoly`,
   `klPoly`, and `zPoly`.
2. Explicit construction of the simplification `si M : FinMatroid (Atom M)` on the rank-1 flats
   of `M`, with `si_isSimple`, `si_rank`, `si_zPoly : (si M).zPoly = M.zPoly`,
   `si_isConnected` (for `2 ≤ M.rank`), and `si_isTwoPlaneUnion_iff`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section IsoAndSi

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Order- and rank-preserving bijection between the lattices of flats of `M` and `N`. -/
structure FlatIso (M : FinMatroid α) (N : FinMatroid β) where
  toFun : Finset α → Finset β
  invFun : Finset β → Finset α
  toFun_isFlat : ∀ ⦃F⦄, M.IsFlat F → N.IsFlat (toFun F)
  invFun_isFlat : ∀ ⦃G⦄, N.IsFlat G → M.IsFlat (invFun G)
  left_inv : ∀ ⦃F⦄, M.IsFlat F → invFun (toFun F) = F
  right_inv : ∀ ⦃G⦄, N.IsFlat G → toFun (invFun G) = G
  subset_iff : ∀ ⦃F₁ F₂⦄, M.IsFlat F₁ → M.IsFlat F₂ → (F₁ ⊆ F₂ ↔ toFun F₁ ⊆ toFun F₂)
  rk_eq : ∀ ⦃F⦄, M.IsFlat F → N.rk (toFun F) = M.rk F
  map_bot : toFun M.botFlat = N.botFlat
  map_top : toFun Finset.univ = Finset.univ

lemma FlatIso.mu_eq {M : FinMatroid α} {N : FinMatroid β} (e : FlatIso M N) :
    ∀ d : ℕ, ∀ F G : Finset α, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      N.mu (e.toFun F) (e.toFun G) = M.mu F G := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro F G hF hG hFG hd
    by_cases hEq : F = G
    · subst hEq
      rw [N.mu_self (e.toFun_isFlat hF), M.mu_self hF]
    · have hFG_lt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hEq⟩
      have hne_f : e.toFun F ≠ e.toFun G := fun h =>
        hEq (by rw [← e.left_inv hF, ← e.left_inv hG, h])
      have hsub_f : e.toFun F ⊆ e.toFun G := (e.subset_iff hF hG).mp hFG
      have hlt_f : e.toFun F ⊂ e.toFun G := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_f, hne_f⟩
      rw [N.mu_of_lt (e.toFun_isFlat hF) (e.toFun_isFlat hG) hlt_f, M.mu_of_lt hF hG hFG_lt]
      congr 1
      refine Finset.sum_bij (fun H' _ => e.invFun H') ?_ ?_ ?_ ?_
      · intro H' hH'
        rw [Finset.mem_erase, N.mem_interval_iff] at hH'
        rw [Finset.mem_erase, M.mem_interval_iff]
        refine ⟨fun h => hH'.1 (by rw [← e.right_inv hH'.2.1, h]), e.invFun_isFlat hH'.2.1, ?_, ?_⟩
        · exact (e.subset_iff hF (e.invFun_isFlat hH'.2.1)).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.1)
        · exact (e.subset_iff (e.invFun_isFlat hH'.2.1) hG).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.2)
      · intro H₁ hH₁ H₂ hH₂ heq
        rw [Finset.mem_erase, N.mem_interval_iff] at hH₁ hH₂
        rw [← e.right_inv hH₁.2.1, ← e.right_inv hH₂.2.1, heq]
      · intro H hH
        rw [Finset.mem_erase, M.mem_interval_iff] at hH
        refine ⟨e.toFun H, ?_, e.left_inv hH.2.1⟩
        rw [Finset.mem_erase, N.mem_interval_iff]
        exact ⟨fun h => hH.1 (by rw [← e.left_inv hH.2.1, ← e.left_inv hG, h]),
          e.toFun_isFlat hH.2.1, (e.subset_iff hF hH.2.1).mp hH.2.2.1,
          (e.subset_iff hH.2.1 hG).mp hH.2.2.2⟩
      · intro H' hH'
        rw [Finset.mem_erase, N.mem_interval_iff] at hH'
        have hH_flat := e.invFun_isFlat hH'.2.1
        have hFH : F ⊆ e.invFun H' :=
          (e.subset_iff hF hH_flat).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.1)
        have hHG : e.invFun H' ⊂ G := Finset.ssubset_iff_subset_ne.mpr
          ⟨(e.subset_iff hH_flat hG).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.2),
           fun h => hH'.1 (by rw [← e.right_inv hH'.2.1, h])⟩
        have h1 : M.rk F ≤ M.rk (e.invFun H') := M.rk_mono hFH
        have h2 : M.rk (e.invFun H') < M.rk G := M.rk_lt_of_ssubset hH_flat hHG
        have hlt_d : M.rk (e.invFun H') - M.rk F < d := by omega
        have hrec := ih _ hlt_d F (e.invFun H') hF hH_flat hFH rfl
        rwa [e.right_inv hH'.2.1] at hrec

lemma FlatIso.charPoly_eq {M : FinMatroid α} {N : FinMatroid β} (e : FlatIso M N)
    {F G : Finset α} (hF : M.IsFlat F) (hG : M.IsFlat G) (_hFG : F ⊆ G) :
    N.charPoly (e.toFun F) (e.toFun G) = M.charPoly F G := by
  unfold charPoly
  refine Finset.sum_bij (fun H' _ => e.invFun H') ?_ ?_ ?_ ?_
  · intro H' hH'
    rw [N.mem_interval_iff] at hH'
    rw [M.mem_interval_iff]
    have hH := e.invFun_isFlat hH'.1
    exact ⟨hH, (e.subset_iff hF hH).mpr (by rw [e.right_inv hH'.1]; exact hH'.2.1),
      (e.subset_iff hH hG).mpr (by rw [e.right_inv hH'.1]; exact hH'.2.2)⟩
  · intro H₁ hH₁ H₂ hH₂ heq
    rw [N.mem_interval_iff] at hH₁ hH₂
    rw [← e.right_inv hH₁.1, ← e.right_inv hH₂.1, heq]
  · intro H hH
    rw [M.mem_interval_iff] at hH
    refine ⟨e.toFun H, ?_, e.left_inv hH.1⟩
    rw [N.mem_interval_iff]
    exact ⟨e.toFun_isFlat hH.1, (e.subset_iff hF hH.1).mp hH.2.1, (e.subset_iff hH.1 hG).mp hH.2.2⟩
  · intro H' hH'
    rw [N.mem_interval_iff] at hH'
    have hH := e.invFun_isFlat hH'.1
    have hFH : F ⊆ e.invFun H' := (e.subset_iff hF hH).mpr (by rw [e.right_inv hH'.1]; exact hH'.2.1)
    have hmu := e.mu_eq _ F (e.invFun H') hF hH hFH rfl
    rw [e.right_inv hH'.1] at hmu
    have hrkH : N.rk H' = M.rk (e.invFun H') := by
      have := e.rk_eq hH; rwa [e.right_inv hH'.1] at this
    rw [hmu, e.rk_eq hG, hrkH]

lemma FlatIso.klPoly_eq {M : FinMatroid α} {N : FinMatroid β} (e : FlatIso M N) :
    ∀ d : ℕ, ∀ F G : Finset α, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      N.klPoly (e.toFun F) (e.toFun G) = M.klPoly F G := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro F G hF hG hFG hd
    by_cases hEq : F = G
    · subst hEq
      rw [N.klPoly_self (e.toFun_isFlat hF), M.klPoly_self hF]
    · have hFG_lt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hEq⟩
      have hne_f : e.toFun F ≠ e.toFun G := fun h =>
        hEq (by rw [← e.left_inv hF, ← e.left_inv hG, h])
      have hsub_f : e.toFun F ⊆ e.toFun G := (e.subset_iff hF hG).mp hFG
      have hlt_f : e.toFun F ⊂ e.toFun G := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_f, hne_f⟩
      rw [N.klPoly_of_lt (e.toFun_isFlat hF) (e.toFun_isFlat hG) hlt_f,
        M.klPoly_of_lt hF hG hFG_lt, e.rk_eq hG, e.rk_eq hF]
      congr 2
      refine Finset.sum_bij (fun H' _ => e.invFun H') ?_ ?_ ?_ ?_
      · intro H' hH'
        rw [Finset.mem_erase, N.mem_interval_iff] at hH'
        rw [Finset.mem_erase, M.mem_interval_iff]
        have hH := e.invFun_isFlat hH'.2.1
        exact ⟨fun h => hH'.1 (by rw [← e.right_inv hH'.2.1, h]), hH,
          (e.subset_iff hF hH).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.1),
          (e.subset_iff hH hG).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.2)⟩
      · intro H₁ hH₁ H₂ hH₂ heq
        rw [Finset.mem_erase, N.mem_interval_iff] at hH₁ hH₂
        rw [← e.right_inv hH₁.2.1, ← e.right_inv hH₂.2.1, heq]
      · intro H hH
        rw [Finset.mem_erase, M.mem_interval_iff] at hH
        refine ⟨e.toFun H, ?_, e.left_inv hH.2.1⟩
        rw [Finset.mem_erase, N.mem_interval_iff]
        exact ⟨fun h => hH.1 (by rw [← e.left_inv hH.2.1, ← e.left_inv hF, h]),
          e.toFun_isFlat hH.2.1, (e.subset_iff hF hH.2.1).mp hH.2.2.1,
          (e.subset_iff hH.2.1 hG).mp hH.2.2.2⟩
      · intro H' hH'
        rw [Finset.mem_erase, N.mem_interval_iff] at hH'
        have hH := e.invFun_isFlat hH'.2.1
        have hFH : F ⊂ e.invFun H' := Finset.ssubset_iff_subset_ne.mpr
          ⟨(e.subset_iff hF hH).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.1),
           fun h => hH'.1 (by rw [← e.right_inv hH'.2.1, ← h])⟩
        have hHG : e.invFun H' ⊆ G :=
          (e.subset_iff hH hG).mpr (by rw [e.right_inv hH'.2.1]; exact hH'.2.2.2)
        have h1 : M.rk F < M.rk (e.invFun H') := M.rk_lt_of_ssubset hF hFH
        have h2 : M.rk (e.invFun H') ≤ M.rk G := M.rk_mono hHG
        have hlt_d : M.rk G - M.rk (e.invFun H') < d := by omega
        have hchi := e.charPoly_eq hF hH hFH.subset
        have hkl := ih _ hlt_d (e.invFun H') G hH hG hHG rfl
        rw [e.right_inv hH'.2.1] at hchi hkl
        rw [hchi, hkl]

lemma FlatIso.zPoly_eq {M : FinMatroid α} {N : FinMatroid β} (e : FlatIso M N) :
    N.zPoly = M.zPoly := by
  unfold zPoly
  refine Finset.sum_bij (fun H' _ => e.invFun H') ?_ ?_ ?_ ?_
  · intro H' hH'
    rw [N.mem_interval_iff] at hH'
    rw [M.mem_interval_iff]
    have hH := e.invFun_isFlat hH'.1
    exact ⟨hH, M.botFlat_subset_of_isFlat hH, Finset.subset_univ _⟩
  · intro H₁ hH₁ H₂ hH₂ heq
    rw [N.mem_interval_iff] at hH₁ hH₂
    rw [← e.right_inv hH₁.1, ← e.right_inv hH₂.1, heq]
  · intro H hH
    rw [M.mem_interval_iff] at hH
    refine ⟨e.toFun H, ?_, e.left_inv hH.1⟩
    rw [N.mem_interval_iff]
    exact ⟨e.toFun_isFlat hH.1, N.botFlat_subset_of_isFlat (e.toFun_isFlat hH.1), Finset.subset_univ _⟩
  · intro H' hH'
    rw [N.mem_interval_iff] at hH'
    have hH := e.invFun_isFlat hH'.1
    have hrkH : N.rk H' = M.rk (e.invFun H') := by
      have := e.rk_eq hH; rwa [e.right_inv hH'.1] at this
    have hkl := e.klPoly_eq _ (e.invFun H') Finset.univ hH M.isFlat_univ (Finset.subset_univ _) rfl
    rw [e.right_inv hH'.1, e.map_top] at hkl
    rw [hrkH, N.rk_botFlat, M.rk_botFlat, hkl]

/-! ### 2. Explicit Simplification `si(M)` on the Rank-1 Flats of `M` -/

/-- Atoms (rank-1 flats) of a finite matroid `M`. -/
abbrev Atom (M : FinMatroid α) := {P : Finset α // P ∈ M.slice M.botFlat Finset.univ 1}

lemma rk_union_botFlat (M : FinMatroid α) (A : Finset α) :
    M.rk (A ∪ M.botFlat) = M.rk A := by
  have h1 : M.rk A ≤ M.rk (A ∪ M.botFlat) := M.rk_mono Finset.subset_union_left
  have hsub := M.rk_submod A M.botFlat
  rw [M.rk_botFlat] at hsub
  omega

lemma atom_rk (M : FinMatroid α) (P : Atom M) : M.rk P.1 = 1 := by
  have h := ((M.mem_slice_iff).mp P.2).2.2.2
  rw [M.rk_botFlat, zero_add] at h
  exact h

lemma atom_isFlat (M : FinMatroid α) (P : Atom M) : M.IsFlat P.1 :=
  ((M.mem_slice_iff).mp P.2).1

lemma atom_inter_eq_botFlat (M : FinMatroid α) {P₁ P₂ : Atom M} (hne : P₁ ≠ P₂) :
    P₁.1 ∩ P₂.1 = M.botFlat := by
  have h1 := atom_isFlat M P₁
  have h2 := atom_isFlat M P₂
  have hr1 := atom_rk M P₁
  have hr2 := atom_rk M P₂
  have hsub : M.botFlat ⊆ P₁.1 ∩ P₂.1 :=
    Finset.subset_inter (M.botFlat_subset_of_isFlat h1) (M.botFlat_subset_of_isFlat h2)
  have hflat := M.isFlat_inter h1 h2
  have hne1 : P₁.1 ∩ P₂.1 ≠ P₁.1 := by
    intro heq
    have h12 : P₁.1 ⊆ P₂.1 := by rw [← heq]; exact Finset.inter_subset_right
    exact hne (Subtype.ext (M.eq_of_subset_of_rk_eq h1 h12 (by omega)))
  have hlt := M.rk_lt_of_ssubset hflat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
  exact (M.eq_of_subset_of_rk_eq M.isFlat_botFlat hsub (by rw [M.rk_botFlat]; omega)).symm

/-- The simplification `si(M)` of any finite matroid `M`, defined on the atoms (rank-1 flats). -/
noncomputable def si (M : FinMatroid α) : FinMatroid (Atom M) where
  rk S := M.rk (S.biUnion Subtype.val)
  rk_le_card S := by
    induction S using Finset.induction_on with
    | empty => simp [M.rk_empty]
    | @insert P S hPS ih =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hPS]
      have hsub := M.rk_submod P.1 (S.biUnion Subtype.val)
      rw [atom_rk M P] at hsub
      omega
  rk_mono _ _ hAB := M.rk_mono (Finset.biUnion_subset_biUnion_of_subset_left _ hAB)
  rk_submod A B := by
    have hunion : (A ∪ B).biUnion Subtype.val =
        A.biUnion Subtype.val ∪ B.biUnion Subtype.val := Finset.union_biUnion
    have hinter_sub : A.biUnion Subtype.val ∩ B.biUnion Subtype.val ⊆
        (A ∩ B).biUnion Subtype.val ∪ M.botFlat := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_biUnion] at hx
      rcases hx with ⟨⟨P₁, hP₁A, hx1⟩, ⟨P₂, hP₂B, hx2⟩⟩
      by_cases heq : P₁ = P₂
      · subst heq
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P₁, Finset.mem_inter.mpr ⟨hP₁A, hP₂B⟩, hx1⟩)
      · have hxbot : x ∈ M.botFlat := by
          rw [← atom_inter_eq_botFlat M heq]
          exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
        exact Finset.mem_union_right _ hxbot
    have hle_inter : M.rk (A.biUnion Subtype.val ∩ B.biUnion Subtype.val) ≤
        M.rk ((A ∩ B).biUnion Subtype.val) := by
      calc M.rk (A.biUnion Subtype.val ∩ B.biUnion Subtype.val)
            ≤ M.rk ((A ∩ B).biUnion Subtype.val ∪ M.botFlat) := M.rk_mono hinter_sub
          _ = M.rk ((A ∩ B).biUnion Subtype.val) := rk_union_botFlat M _
    have hge_inter : M.rk ((A ∩ B).biUnion Subtype.val) ≤
        M.rk (A.biUnion Subtype.val ∩ B.biUnion Subtype.val) := by
      refine M.rk_mono ?_
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨P, hP, hxP⟩
      rw [Finset.mem_inter] at hP
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hP.1, hxP⟩, Finset.mem_biUnion.mpr ⟨P, hP.2, hxP⟩⟩
    have hsub := M.rk_submod (A.biUnion Subtype.val) (B.biUnion Subtype.val)
    rw [hunion]
    omega

lemma si_isSimple (M : FinMatroid α) : (si M).IsSimple := by
  intro S hS
  have hle : (si M).rk S ≤ S.card := (si M).rk_le_card S
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp [si, M.rk_empty]
  · by_cases h1 : S.card = 1
    · obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp h1
      simp [si, atom_rk M P]
    · have h2 : S.card = 2 := by omega
      obtain ⟨P₁, P₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      have hne_val : P₁.1 ≠ P₂.1 := fun h => hne (Subtype.ext h)
      have hnot_sub : ¬ (P₂.1 ⊆ P₁.1) := fun hsub =>
        hne_val (M.eq_of_subset_of_rk_eq (atom_isFlat M P₂) hsub
          (by rw [atom_rk M P₁, atom_rk M P₂])).symm
      have hssub : P₁.1 ⊂ P₁.1 ∪ P₂.1 := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq => hnot_sub (heq ▸ Finset.subset_union_right)⟩
      have hlt : 1 < M.rk (P₁.1 ∪ P₂.1) := by
        have hlt_raw := M.rk_lt_of_ssubset (atom_isFlat M P₁) hssub
        have hr1 := atom_rk M P₁
        omega
      have hbi : ({P₁, P₂} : Finset (Atom M)).biUnion Subtype.val = P₁.1 ∪ P₂.1 := by simp
      have hle2 : M.rk (P₁.1 ∪ P₂.1) ≤ 2 := by
        simpa [si, hbi, Finset.card_pair hne] using hle
      change M.rk (({P₁, P₂} : Finset (Atom M)).biUnion Subtype.val) = ({P₁, P₂} : Finset (Atom M)).card
      rw [hbi, Finset.card_pair hne]
      omega

/-- Lattice isomorphism between `M` and its simplification `si(M)`. -/
noncomputable def siFlatIso (M : FinMatroid α) : FlatIso M (si M) where
  toFun F := Finset.univ.filter (fun P : Atom M => P.1 ⊆ F)
  invFun S := M.botFlat ∪ S.biUnion Subtype.val
  toFun_isFlat F hF := by
    intro P hP
    have hnot : ¬ (P.1 ⊆ F) := by simpa using hP
    obtain ⟨x, hxP, hxF⟩ := Finset.not_subset.mp hnot
    have hbi_eq : (Finset.univ.filter (fun Q : Atom M => Q.1 ⊆ F)).biUnion Subtype.val ∪ M.botFlat = F := by
      apply Finset.Subset.antisymm
      · refine Finset.union_subset ?_ (M.botFlat_subset_of_isFlat hF)
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨Q, hQ, hyQ⟩
        exact (Finset.mem_filter.mp hQ).2 hyQ
      · intro y hyF
        by_cases hy0 : y ∈ M.botFlat
        · exact Finset.mem_union_right _ hy0
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ?_)
          let Qy : Finset α := M.cl (insert y M.botFlat)
          have hQy_mem : Qy ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
            ⟨M.isFlat_cl _, (Finset.subset_insert y M.botFlat).trans (M.subset_cl _),
             Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hy0]⟩
          refine ⟨⟨Qy, hQy_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            M.subset_cl _ (Finset.mem_insert_self y M.botFlat)⟩
          exact M.cl_subset_of_isFlat hF (Finset.insert_subset hyF (M.botFlat_subset_of_isFlat hF))
    change M.rk ((Finset.univ.filter (fun Q : Atom M => Q.1 ⊆ F)).biUnion Subtype.val) <
      M.rk ((insert P (Finset.univ.filter (fun Q : Atom M => Q.1 ⊆ F))).biUnion Subtype.val)
    rw [Finset.biUnion_insert,
      ← rk_union_botFlat M ((Finset.univ.filter (fun Q : Atom M => Q.1 ⊆ F)).biUnion Subtype.val),
      hbi_eq,
      ← rk_union_botFlat M (P.1 ∪ (Finset.univ.filter (fun Q : Atom M => Q.1 ⊆ F)).biUnion Subtype.val)]
    have hsub : insert x F ⊆ P.1 ∪ (Finset.univ.filter (fun Q : Atom M => Q.1 ⊆ F)).biUnion Subtype.val ∪ M.botFlat := by
      rw [Finset.union_assoc, hbi_eq]
      exact Finset.insert_subset (Finset.mem_union_left _ hxP) Finset.subset_union_right
    exact lt_of_lt_of_le (hF x hxF) (M.rk_mono hsub)
  invFun_isFlat S hS := by
    intro x hx
    have hx0 : x ∉ M.botFlat := fun h => hx (Finset.mem_union_left _ h)
    let Px : Finset α := M.cl (insert x M.botFlat)
    have hPx_mem : Px ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
      ⟨M.isFlat_cl _, (Finset.subset_insert x M.botFlat).trans (M.subset_cl _),
       Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hx0]⟩
    have hPx_notS : (⟨Px, hPx_mem⟩ : Atom M) ∉ S := by
      intro hmem
      have hxPx : x ∈ Px := M.subset_cl _ (Finset.mem_insert_self x M.botFlat)
      exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨Px, hPx_mem⟩, hmem, hxPx⟩))
    have hlt := hS ⟨Px, hPx_mem⟩ hPx_notS
    change M.rk (S.biUnion Subtype.val) < M.rk ((insert ⟨Px, hPx_mem⟩ S).biUnion Subtype.val) at hlt
    rw [Finset.biUnion_insert] at hlt
    dsimp only at hlt
    have hL : M.rk (M.botFlat ∪ S.biUnion Subtype.val) = M.rk (S.biUnion Subtype.val) := by
      rw [Finset.union_comm, rk_union_botFlat]
    have hPx_sub : Px ⊆ M.cl (insert x (M.botFlat ∪ S.biUnion Subtype.val)) :=
      M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x _))
          (Finset.subset_union_left.trans ((Finset.subset_insert x _).trans (M.subset_cl _))))
    have hU_sub : Px ∪ S.biUnion Subtype.val ⊆ M.cl (insert x (M.botFlat ∪ S.biUnion Subtype.val)) :=
      Finset.union_subset hPx_sub
        (Finset.subset_union_right.trans ((Finset.subset_insert x _).trans (M.subset_cl _)))
    have hR : M.rk (Px ∪ S.biUnion Subtype.val) ≤ M.rk (insert x (M.botFlat ∪ S.biUnion Subtype.val)) := by
      rw [← M.rk_cl (insert x _)]
      exact M.rk_mono hU_sub
    omega
  left_inv F hF := by
    apply Finset.Subset.antisymm
    · refine Finset.union_subset (M.botFlat_subset_of_isFlat hF) ?_
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨Q, hQ, hyQ⟩
      exact (Finset.mem_filter.mp hQ).2 hyQ
    · intro y hyF
      by_cases hy0 : y ∈ M.botFlat
      · exact Finset.mem_union_left _ hy0
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        let Qy : Finset α := M.cl (insert y M.botFlat)
        have hQy_mem : Qy ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨M.isFlat_cl _, (Finset.subset_insert y M.botFlat).trans (M.subset_cl _),
           Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hy0]⟩
        refine ⟨⟨Qy, hQy_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          M.subset_cl _ (Finset.mem_insert_self y M.botFlat)⟩
        exact M.cl_subset_of_isFlat hF (Finset.insert_subset hyF (M.botFlat_subset_of_isFlat hF))
  right_inv S hS := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hPsub
      by_contra hPS
      have hlt := hS P hPS
      change M.rk (S.biUnion Subtype.val) < M.rk ((insert P S).biUnion Subtype.val) at hlt
      rw [Finset.biUnion_insert] at hlt
      have hle : M.rk (P.1 ∪ S.biUnion Subtype.val) ≤ M.rk (S.biUnion Subtype.val) := by
        calc M.rk (P.1 ∪ S.biUnion Subtype.val)
              ≤ M.rk (M.botFlat ∪ S.biUnion Subtype.val) :=
                M.rk_mono (Finset.union_subset hPsub Finset.subset_union_right)
            _ = M.rk (S.biUnion Subtype.val) := by rw [Finset.union_comm, rk_union_botFlat]
      omega
    · intro hPS x hxP
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hPS, hxP⟩)
  subset_iff F₁ F₂ hF₁ hF₂ := by
    constructor
    · intro h12 P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact hP.trans h12
    · intro hsub x hx1
      by_cases hx0 : x ∈ M.botFlat
      · exact M.botFlat_subset_of_isFlat hF₂ hx0
      · let Qx : Finset α := M.cl (insert x M.botFlat)
        have hQx_mem : Qx ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨M.isFlat_cl _, (Finset.subset_insert x M.botFlat).trans (M.subset_cl _),
           Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hx0]⟩
        have hQx1 : Qx ⊆ F₁ :=
          M.cl_subset_of_isFlat hF₁ (Finset.insert_subset hx1 (M.botFlat_subset_of_isFlat hF₁))
        have hQx2 : Qx ⊆ F₂ := by
          have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨Qx, hQx_mem⟩ : Atom M), hQx1⟩)
          exact (Finset.mem_filter.mp this).2
        exact hQx2 (M.subset_cl _ (Finset.mem_insert_self x M.botFlat))
  rk_eq F hF := by
    change M.rk ((Finset.univ.filter (fun P : Atom M => P.1 ⊆ F)).biUnion Subtype.val) = M.rk F
    rw [← rk_union_botFlat M _]
    have heq : (Finset.univ.filter (fun P : Atom M => P.1 ⊆ F)).biUnion Subtype.val ∪ M.botFlat = F := by
      apply Finset.Subset.antisymm
      · refine Finset.union_subset ?_ (M.botFlat_subset_of_isFlat hF)
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨Q, hQ, hyQ⟩
        exact (Finset.mem_filter.mp hQ).2 hyQ
      · intro y hyF
        by_cases hy0 : y ∈ M.botFlat
        · exact Finset.mem_union_right _ hy0
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ?_)
          let Qy : Finset α := M.cl (insert y M.botFlat)
          have hQy_mem : Qy ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
            ⟨M.isFlat_cl _, (Finset.subset_insert y M.botFlat).trans (M.subset_cl _),
             Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hy0]⟩
          refine ⟨⟨Qy, hQy_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            M.subset_cl _ (Finset.mem_insert_self y M.botFlat)⟩
          exact M.cl_subset_of_isFlat hF (Finset.insert_subset hyF (M.botFlat_subset_of_isFlat hF))
    rw [heq]
  map_bot := by
    rw [(si M).botFlat_eq_empty_of_isSimple (si_isSimple M)]
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsub
    have hr1 := atom_rk M P
    have hr0 := M.rk_eq_zero_of_subset_botFlat P.1 hsub
    omega
  map_top := by
    ext P
    simp

lemma si_rank (M : FinMatroid α) : (si M).rank = M.rank := by
  have h := (siFlatIso M).rk_eq M.isFlat_univ
  rw [(siFlatIso M).map_top] at h
  exact h

lemma si_zPoly (M : FinMatroid α) : (si M).zPoly = M.zPoly :=
  (siFlatIso M).zPoly_eq

lemma botFlat_eq_empty_of_isConnected (M : FinMatroid α) (hr : 2 ≤ M.rank) (hC : M.IsConnected) :
    M.botFlat = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx0
  have hr0 : M.rk {x} = 0 := by simpa [botFlat] using hx0
  have hcard1 : 1 ≤ ({x} : Finset α).card := by simp
  have hcard2 : 1 ≤ ({x} : Finset α)ᶜ.card := by
    by_contra hlt
    have h0 : ({x} : Finset α)ᶜ.card = 0 := by omega
    have hemp : ({x} : Finset α)ᶜ = ∅ := Finset.card_eq_zero.mp h0
    have huniv : Finset.univ = ({x} : Finset α) := by
      ext y
      simp only [Finset.mem_univ, true_iff]
      by_contra hy
      have : y ∈ ({x} : Finset α)ᶜ := by simpa using hy
      rw [hemp] at this
      exact Finset.notMem_empty y this
    have hru : M.rank = 0 := by change M.rk Finset.univ = 0; rw [huniv, hr0]
    omega
  have hc := hC {x} hcard1 hcard2
  have hle : M.rk ({x} : Finset α)ᶜ ≤ M.rank := M.rk_mono (Finset.subset_univ _)
  omega

lemma si_isConnected (M : FinMatroid α) (hr : 2 ≤ M.rank) (hC : M.IsConnected) :
    (si M).IsConnected := by
  intro S hS1 hS2
  have hbot : M.botFlat = ∅ := botFlat_eq_empty_of_isConnected M hr hC
  let A : Finset α := S.biUnion Subtype.val
  have hA1 : 1 ≤ A.card := by
    obtain ⟨P, hPS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hPne : P.1.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := atom_rk M P; rw [hemp, M.rk_empty] at this; omega
    obtain ⟨x, hxP⟩ := hPne
    exact Finset.card_pos.mpr ⟨x, Finset.mem_biUnion.mpr ⟨P, hPS, hxP⟩⟩
  have hAc_sub : Aᶜ ⊆ Sᶜ.biUnion Subtype.val := by
    intro x hx
    have hxnotA : x ∉ A := by simpa using hx
    have hx0 : x ∉ M.botFlat := by rw [hbot]; exact Finset.notMem_empty x
    let Px : Finset α := M.cl (insert x M.botFlat)
    have hPx_mem : Px ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
      ⟨M.isFlat_cl _, (Finset.subset_insert x M.botFlat).trans (M.subset_cl _),
       Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hx0]⟩
    have hxPx : x ∈ Px := M.subset_cl _ (Finset.mem_insert_self x M.botFlat)
    have hPx_notS : (⟨Px, hPx_mem⟩ : Atom M) ∉ S := fun hmem =>
      hxnotA (Finset.mem_biUnion.mpr ⟨⟨Px, hPx_mem⟩, hmem, hxPx⟩)
    exact Finset.mem_biUnion.mpr ⟨⟨Px, hPx_mem⟩, Finset.mem_compl.mpr hPx_notS, hxPx⟩
  have hAc1 : 1 ≤ Aᶜ.card := by
    obtain ⟨Q, hQSc⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    have hQne : Q.1.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have := atom_rk M Q; rw [hemp, M.rk_empty] at this; omega
    obtain ⟨y, hyQ⟩ := hQne
    have hynotA : y ∉ A := by
      intro hyA
      rcases Finset.mem_biUnion.mp hyA with ⟨P, hPS, hyP⟩
      have hnePQ : P ≠ Q := fun h => (Finset.mem_compl.mp hQSc) (h ▸ hPS)
      have hybot : y ∈ M.botFlat := by
        rw [← atom_inter_eq_botFlat M hnePQ]; exact Finset.mem_inter.mpr ⟨hyP, hyQ⟩
      rw [hbot] at hybot
      exact Finset.notMem_empty y hybot
    exact Finset.card_pos.mpr ⟨y, Finset.mem_compl.mpr hynotA⟩
  have hc := hC A hA1 hAc1
  have hrkAc : M.rk Aᶜ ≤ (si M).rk Sᶜ := M.rk_mono hAc_sub
  rw [si_rank M]
  change M.rank + 1 ≤ M.rk A + (si M).rk Sᶜ
  omega

lemma si_isTwoPlaneUnion_iff (M : FinMatroid α) :
    (si M).IsTwoPlaneUnion ↔ M.IsTwoPlaneUnion := by
  let e := siFlatIso M
  constructor
  · rintro ⟨T₁, T₂, hT₁, hT₂, hr₁, hr₂, hunion⟩
    refine ⟨e.invFun T₁, e.invFun T₂, e.invFun_isFlat hT₁, e.invFun_isFlat hT₂, ?_, ?_, ?_⟩
    · have := e.rk_eq (e.invFun_isFlat hT₁); rw [e.right_inv hT₁] at this; omega
    · have := e.rk_eq (e.invFun_isFlat hT₂); rw [e.right_inv hT₂] at this; omega
    · ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      dsimp only [e, siFlatIso]
      by_cases hx0 : x ∈ M.botFlat
      · exact Or.inl (Finset.mem_union_left _ hx0)
      · let Px : Finset α := M.cl (insert x M.botFlat)
        have hPx_mem : Px ∈ M.slice M.botFlat Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨M.isFlat_cl _, (Finset.subset_insert x M.botFlat).trans (M.subset_cl _),
           Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hx0]⟩
        have hmem : (⟨Px, hPx_mem⟩ : Atom M) ∈ T₁ ∪ T₂ := by rw [hunion]; exact Finset.mem_univ _
        have hxPx : x ∈ Px := M.subset_cl _ (Finset.mem_insert_self x M.botFlat)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨Px, hPx_mem⟩, h1, hxPx⟩))
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨Px, hPx_mem⟩, h2, hxPx⟩))
  · rintro ⟨S₁, S₂, hS₁, hS₂, hr₁, hr₂, hunion⟩
    refine ⟨e.toFun S₁, e.toFun S₂, e.toFun_isFlat hS₁, e.toFun_isFlat hS₂,
      by rw [e.rk_eq hS₁, hr₁], by rw [e.rk_eq hS₂, hr₂], ?_⟩
    ext P
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    dsimp only [e, siFlatIso]
    have hnot : ¬ (P.1 ⊆ M.botFlat) := fun h => by
      have := atom_rk M P; have := M.rk_eq_zero_of_subset_botFlat P.1 h; omega
    obtain ⟨x, hxP, hx0⟩ := Finset.not_subset.mp hnot
    have hPeq : M.cl (insert x M.botFlat) = P.1 := by
      have hsub := M.cl_subset_of_isFlat (atom_isFlat M P)
        (Finset.insert_subset hxP (M.botFlat_subset_of_isFlat (atom_isFlat M P)))
      exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub
        (by rw [M.rk_cl_insert_eq_succ M.isFlat_botFlat hx0, M.rk_botFlat, atom_rk M P])
    have hxU : x ∈ S₁ ∪ S₂ := by rw [hunion]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hxU with hx1 | hx2
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, hPeq ▸
        M.cl_subset_of_isFlat hS₁ (Finset.insert_subset hx1 (M.botFlat_subset_of_isFlat hS₁))⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, hPeq ▸
        M.cl_subset_of_isFlat hS₂ (Finset.insert_subset hx2 (M.botFlat_subset_of_isFlat hS₂))⟩

end IsoAndSi

end ZmRank5RealRoots
