module

public import ZmRank5RealRoots.Rank4DiscCases

/-!
# Main Rank-4 Discriminant Theorem (Sections 5.2 and 5.5 + Simplification Lift)

Completes the sharp discriminant bound `Δ₄(M) = z₁(M)² - 4 (z₂(M) - 2) ≥ 0` for every finite
matroid `M` of rank `4`, together with:
- exact equality characterization `Δ₄(M) = 0 ↔ M.IsRank4DoubleUniform` (`si(M) ≅ U_{2, a} ⊕ U_{2, a}`),
- strict quantitative bound `M.IsConnected → 8 ≤ Δ₄(M)`.

Structure:
1. **Section 5.2 (`hyperplane_pair_partition`):** Exact pair-counting bound on `H3.powersetCard 2`
   (Eq. (7) of the proof), connecting `|E₂|`, `∑_{L ∈ E_{≥3}} C(d₃(L), 2)`, and `∑_p p₁(si(M/p))`.
2. **Section 5.5 (`disc_caseC_ge_eight`):** When `G₂` has no edge between two vertices of degree
   `≥ 2` and `U₄ ≤ 1`, proves the star-line injection `H ↦ M.cl Hᶜ`, applies the handshake
   identity `2 |E₂| - W₃ = ∑_{H ∈ H3} (degG2 H - 1)` together with Lemma 4.1 (`rank3_p1_with_u34_slack`),
   obtains `6 ≤ Δ₄(M)`, and upgrades to `8 ≤ Δ₄(M)` via `Δ₄(M) % 4 ∈ {0, 1}`.
3. **Assembly & Simplification Lift (`zPoly_rank4_disc_nonneg_proof`):** Combines Section 5.1,
   Case A, Case B, and Case C for simple rank-4 matroids, then lifts to arbitrary finite rank-4
   matroids via `M.simplify`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Section 5.2: Degree-2 Hyperplane Graph `G₂` and Pair Partition Eq. (7) -/

/-- If `L` is a line contained in exactly 2 hyperplanes `H₁ ≠ H₂` of a simple rank-4 matroid `M`,
then `H₁ ∪ H₂ = Finset.univ`. -/
private lemma union_eq_univ_of_d3_eq_two (M : FinMatroid α) (_hS : M.IsSimple) (_hr : M.rank = 4)
    {L H₁ H₂ : Finset α} (hL : M.IsFlat L) (hLrk : M.rk L = 2)
    (hH₁ : M.IsFlat H₁) (hH₂ : M.IsFlat H₂) (hH₁_rk : M.rk H₁ = 3) (hH₂_rk : M.rk H₂ = 3)
    (hLH1 : L ⊆ H₁) (hLH2 : L ⊆ H₂) (hne : H₁ ≠ H₂)
    (hd2 : ((M.slice M.botFlat Finset.univ 3).filter (fun H => L ⊆ H)).card = 2) :
    H₁ ∪ H₂ = Finset.univ := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple _hS
  have hmem1 : H₁ ∈ (M.slice M.botFlat Finset.univ 3).filter (fun H => L ⊆ H) :=
    Finset.mem_filter.mpr ⟨(M.mem_slice_iff).mpr
      ⟨hH₁, by rw [hbot]; exact Finset.empty_subset _, Finset.subset_univ _, by rw [M.rk_botFlat]; omega⟩, hLH1⟩
  have hmem2 : H₂ ∈ (M.slice M.botFlat Finset.univ 3).filter (fun H => L ⊆ H) :=
    Finset.mem_filter.mpr ⟨(M.mem_slice_iff).mpr
      ⟨hH₂, by rw [hbot]; exact Finset.empty_subset _, Finset.subset_univ _, by rw [M.rk_botFlat]; omega⟩, hLH2⟩
  have hset_eq : (M.slice M.botFlat Finset.univ 3).filter (fun H => L ⊆ H) = {H₁, H₂} := by
    have hsub : ({H₁, H₂} : Finset (Finset α)) ⊆ (M.slice M.botFlat Finset.univ 3).filter (fun H => L ⊆ H) :=
      Finset.insert_subset hmem1 (Finset.singleton_subset_iff.mpr hmem2)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hd2, Finset.card_pair hne])).symm
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hxL : x ∈ L
  · exact Or.inl (hLH1 hxL)
  · let H := M.cl (insert x L)
    have hHmem : H ∈ (M.slice M.botFlat Finset.univ 3).filter (fun K => L ⊆ K) :=
      Finset.mem_filter.mpr ⟨(M.mem_slice_iff).mpr
        ⟨M.isFlat_cl _, by rw [hbot]; exact Finset.empty_subset _, Finset.subset_univ _,
         by rw [M.rk_botFlat, zero_add, M.rk_cl_insert_eq_succ hL hxL, hLrk]⟩,
        (Finset.subset_insert x L).trans (M.subset_cl _)⟩
    rw [hset_eq, Finset.mem_insert, Finset.mem_singleton] at hHmem
    have hxH : x ∈ H := M.subset_cl _ (Finset.mem_insert_self x L)
    rcases hHmem with h | h
    · exact Or.inl (h ▸ hxH)
    · exact Or.inr (h ▸ hxH)

/-- **Section 5.2 Pair Partition Inequality (Eq. (7)):**
For every simple rank-4 matroid `M`,
`|E₂| + ∑_{L ∈ E_{≥3}} C(d₃(L), 2) + ∑_p p₁(si(M/p)) ≤ C(W₃, 2)`. -/
private lemma hyperplane_pair_partition (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4) :
    let H3 := M.slice M.botFlat Finset.univ 3
    let L2 := M.slice M.botFlat Finset.univ 2
    let d3 := fun L : Finset α => (H3.filter (fun H => L ⊆ H)).card
    let E2 := L2.filter (fun L => d3 L = 2)
    let Ege3 := L2.filter (fun L => 3 ≤ d3 L)
    E2.card + (∑ L ∈ Ege3, Nat.choose (d3 L) 2) +
      (∑ p : α, (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).disjointLinePairs) ≤
      Nat.choose H3.card 2 := by
  intro H3 L2 d3 E2 Ege3
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  let QL (L : Finset α) := (H3.powersetCard 2).filter (fun e => meetOfPair e = L)
  let Qp (p : α) := (H3.powersetCard 2).filter (fun e => meetOfPair e = {p})
  -- For every line `L ∈ L2`, `QL L = (H3.filter (L ⊆ ·)).powersetCard 2`, so `(QL L).card = C(d3 L, 2)`.
  have hQL_card : ∀ L ∈ L2, (QL L).card = Nat.choose (d3 L) 2 := by
    intro L hL
    have hLm := (M.mem_slice_iff).mp hL
    rw [M.rk_botFlat, zero_add] at hLm
    have heq : QL L = (H3.filter (fun H => L ⊆ H)).powersetCard 2 := by
      ext e
      simp only [QL, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨heH3, hcard2⟩, hmeet⟩
        refine ⟨fun H hH => Finset.mem_filter.mpr ⟨heH3 hH, ?_⟩, hcard2⟩
        intro x hxL
        have hxm : x ∈ meetOfPair e := hmeet.symm ▸ hxL
        exact (Finset.mem_filter.mp hxm).2 H hH
      · rintro ⟨heSub, hcard2⟩
        obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
        have h1 := Finset.mem_filter.mp (heSub (Finset.mem_insert_self _ _))
        have h2 := Finset.mem_filter.mp (heSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hH1m := (M.mem_slice_iff).mp h1.1
        have hH2m := (M.mem_slice_iff).mp h2.1
        rw [M.rk_botFlat, zero_add] at hH1m hH2m
        refine ⟨⟨fun H hH => (Finset.mem_filter.mp (heSub hH)).1, Finset.card_pair hne⟩, ?_⟩
        rw [meetOfPair_pair]
        have hLsub : L ⊆ H₁ ∩ H₂ := Finset.subset_inter h1.2 h2.2
        have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq hH1m.1
          (by rw [← h]; exact Finset.inter_subset_right) (by omega))
        have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH1m.1 hH2m.1)
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
        have hge : 2 ≤ M.rk (H₁ ∩ H₂) := hLm.2.2.2 ▸ M.rk_mono hLsub
        exact (M.eq_of_subset_of_rk_eq hLm.1 hLsub (by omega)).symm
    rw [heq, Finset.card_powersetCard]
  -- Every line `L ∈ L2` has `d3 L ≥ 2`, so `L2 = E2 ∪ Ege3` disjointly!
  have hd3_ge2 : ∀ L ∈ L2, 2 ≤ d3 L := by
    intro L hL
    have hLm := (M.mem_slice_iff).mp hL
    rw [M.rk_botFlat, zero_add] at hLm
    have heq : H3.filter (fun H => L ⊆ H) = M.slice L Finset.univ 1 := by
      ext H
      simp only [H3, Finset.mem_filter, mem_slice_iff, hbot, M.rk_empty, zero_add,
        Finset.empty_subset, Finset.subset_univ, true_and, hLm.2.2.2]
      tauto
    rw [show d3 L = (M.slice L Finset.univ 1).card from congrArg Finset.card heq]
    exact M.card_slice_one_ge_two hLm.1 M.isFlat_univ (Finset.subset_univ L) (by change 2 ≤ M.rank - M.rk L; omega)
  have hL2_part : E2 ∪ Ege3 = L2 := by
    ext L; simp only [E2, Ege3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have h2 := hd3_ge2 L h
      by_cases he : d3 L = 2
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, by omega⟩
  have hE_disj : Disjoint E2 Ege3 := Finset.disjoint_left.mpr fun L h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  -- Pairwise disjointness of `QL` over `L2`, `Qp` over `univ`, and between `L2.biUnion QL` and `univ.biUnion Qp`.
  have hQL_disj : Set.PairwiseDisjoint (L2 : Set (Finset α)) QL := fun L₁ _ L₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hQp_disj : Set.PairwiseDisjoint ((Finset.univ : Finset α) : Set α) Qp := fun p₁ _ p₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => hne (Finset.singleton_injective
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hLP_disj : Disjoint (L2.biUnion QL) (Finset.univ.biUnion Qp) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases Finset.mem_biUnion.mp h1 with ⟨L, hL, h1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨p, _, h2⟩
      have heq : L = {p} := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have hrkL := ((M.mem_slice_iff).mp hL).2.2.2
      rw [M.rk_botFlat, zero_add, heq, M.rk_singleton_of_isSimple hS p] at hrkL
      omega
  have hsub : L2.biUnion QL ∪ Finset.univ.biUnion Qp ⊆ H3.powersetCard 2 :=
    Finset.union_subset (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_union_of_disjoint hLP_disj,
    Finset.card_biUnion hQL_disj, Finset.card_biUnion hQp_disj,
    ← hL2_part, Finset.sum_union hE_disj] at hc
  have hE2_sum : ∑ L ∈ E2, (QL L).card = E2.card := by
    calc ∑ L ∈ E2, (QL L).card = ∑ _L ∈ E2, 1 := Finset.sum_congr rfl fun L hL => by
          rw [hQL_card L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2]; decide
      _ = E2.card := by simp
  have hEge3_sum : ∑ L ∈ Ege3, (QL L).card = ∑ L ∈ Ege3, Nat.choose (d3 L) 2 :=
    Finset.sum_congr rfl fun L hL => hQL_card L (Finset.mem_filter.mp hL).1
  have hQp_sum : ∑ p : α, (Qp p).card =
      ∑ p : α, (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).disjointLinePairs :=
    Finset.sum_congr rfl fun p _ => (M.contractFlat_singleton_disjointLinePairs hS hr p).symm
  rw [hE2_sum, hEge3_sum, hQp_sum] at hc
  exact hc

/-! ### 2. Section 5.5: Case C (No Adjacent Degree-`≥ 2` Vertices in `G₂`, and `U₄ ≤ 1`) -/

/-- **Complete Case C (Section 5.5):** If `M` is connected simple rank 4, `G₂` has no edge between
two vertices of degree `≥ 2`, and `U₄ ≤ 1`, then `Δ₄(M) ≥ 6` and hence (by `Δ₄ % 4 ∈ {0, 1}`)
`8 ≤ Δ₄(M)`. -/
private lemma disc_caseC_ge_eight (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    (hconn : M.IsConnected)
    (hnoA :
      let H3 := M.slice M.botFlat Finset.univ 3
      let L2 := M.slice M.botFlat Finset.univ 2
      let E2 := L2.filter (fun L => (H3.filter (fun H => L ⊆ H)).card = 2)
      let nbhd := fun H : Finset α => H3.filter (fun H' => H' ≠ H ∧ H ∩ H' ∈ E2)
      ∀ H₁ ∈ H3, ∀ H₂ ∈ H3, H₁ ≠ H₂ → H₁ ∩ H₂ ∈ E2 →
        ¬ (2 ≤ (nbhd H₁).card ∧ 2 ≤ (nbhd H₂).card))
    (hU4 : (Finset.univ.filter (fun p : α =>
        Fintype.card (M.CoverAtom {p}) = 4 ∧
        ∀ S : Finset (M.CoverAtom {p}),
          (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = min 3 S.card)).card ≤ 1) :
    8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  set H3 := M.slice M.botFlat Finset.univ 3
  set L2 := M.slice M.botFlat Finset.univ 2
  let d3 (L : Finset α) : ℕ := (H3.filter (fun H => L ⊆ H)).card
  set E2 := L2.filter (fun L => d3 L = 2)
  set Ege3 := L2.filter (fun L => 3 ≤ d3 L)
  let nbhd (H : Finset α) : Finset (Finset α) := H3.filter (fun H' => H' ≠ H ∧ H ∩ H' ∈ E2)
  let isU34 (p : α) : Prop :=
    Fintype.card (M.CoverAtom {p}) = 4 ∧
    ∀ S : Finset (M.CoverAtom {p}),
      (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = min 3 S.card
  set Stars := H3.filter (fun H => 2 ≤ (nbhd H).card)
  -- Helper: adjacency in `G₂` implies `H₁ ∪ H₂ = univ` (so `H₁ᶜ ⊆ H₂`).
  have hadj_compl : ∀ H₁ ∈ H3, ∀ H₂ ∈ H3, H₂ ∈ nbhd H₁ → H₁ᶜ ⊆ H₂ := by
    intro H₁ hH1 H₂ hH2 hmem
    have hm := (Finset.mem_filter.mp hmem).2
    have hH1m := (M.mem_slice_iff).mp hH1
    have hH2m := (M.mem_slice_iff).mp hH2
    rw [M.rk_botFlat, zero_add] at hH1m hH2m
    have hLm := (M.mem_slice_iff).mp (Finset.mem_filter.mp hm.2).1
    rw [M.rk_botFlat, zero_add] at hLm
    have hU := M.union_eq_univ_of_d3_eq_two hS hr hLm.1 hLm.2.2.2 hH1m.1 hH2m.1 hH1m.2.2.2 hH2m.2.2.2
      Finset.inter_subset_left Finset.inter_subset_right hm.1.symm (Finset.mem_filter.mp hm.2).2
    intro x hx
    rcases Finset.mem_union.mp (hU ▸ Finset.mem_univ x) with h | h
    · exact ((Finset.mem_compl.mp hx) h).elim
    · exact h
  -- Step 1: Handshake identity `∑_{H ∈ H3} (nbhd H).card = 2 * E2.card`!
  have hhandshake : ∑ H ∈ H3, (nbhd H).card = 2 * E2.card := by
    let ord := (H3 ×ˢ H3).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∩ p.2 ∈ E2)
    have hLHS : ord.card = ∑ H ∈ H3, (nbhd H).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun H' _ => ?_
      by_cases h : H ≠ H' ∧ H ∩ H' ∈ E2
      · simp [h, h.1.symm]
      · have h' : ¬ (H' ≠ H ∧ H ∩ H' ∈ E2) := fun ⟨a, b⟩ => h ⟨a.symm, b⟩
        simp [h, h']
    have hRHS : ord.card = 2 * E2.card := by
      have hbi : ord = E2.biUnion (fun L =>
          ((H3.filter (fun H => L ⊆ H)) ×ˢ (H3.filter (fun H => L ⊆ H))).filter (fun p => p.1 ≠ p.2)) := by
        ext ⟨H₁, H₂⟩
        simp only [ord, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨h1, h2⟩, hne, hE2⟩
          exact ⟨H₁ ∩ H₂, hE2, ⟨⟨h1, Finset.inter_subset_left⟩, ⟨h2, Finset.inter_subset_right⟩⟩, hne⟩
        · rintro ⟨L, hLE2, ⟨⟨h1, hL1⟩, ⟨h2, hL2⟩⟩, hne⟩
          have hH1m := (M.mem_slice_iff).mp h1
          have hH2m := (M.mem_slice_iff).mp h2
          have hLm := (M.mem_slice_iff).mp (Finset.mem_filter.mp hLE2).1
          rw [M.rk_botFlat, zero_add] at hH1m hH2m hLm
          have hLsub : L ⊆ H₁ ∩ H₂ := Finset.subset_inter hL1 hL2
          have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq hH1m.1
            (by rw [← h]; exact Finset.inter_subset_right) (by omega))
          have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH1m.1 hH2m.1)
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
          have hge : 2 ≤ M.rk (H₁ ∩ H₂) := hLm.2.2.2 ▸ M.rk_mono hLsub
          have heq : L = H₁ ∩ H₂ := M.eq_of_subset_of_rk_eq hLm.1 hLsub (by omega)
          exact ⟨⟨h1, h2⟩, hne, heq ▸ hLE2⟩
      rw [hbi, Finset.card_biUnion]
      · calc ∑ L ∈ E2, (((H3.filter (fun H => L ⊆ H)) ×ˢ (H3.filter (fun H => L ⊆ H))).filter
                (fun p => p.1 ≠ p.2)).card
              = ∑ _L ∈ E2, 2 := Finset.sum_congr rfl fun L hL => by
                have hd2 : (H3.filter (fun H => L ⊆ H)).card = 2 := (Finset.mem_filter.mp hL).2
                obtain ⟨A, B, hAB, hEq⟩ := Finset.card_eq_two.mp hd2
                rw [hEq]
                have hset : (({A, B} : Finset (Finset α)) ×ˢ ({A, B} : Finset (Finset α))).filter
                    (fun p => p.1 ≠ p.2) = {(A, B), (B, A)} := by
                  ext ⟨X, Y⟩
                  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                    Finset.mem_singleton, Prod.mk.injEq]
                  constructor
                  · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩
                    · exact (hne rfl).elim
                    · exact Or.inl ⟨rfl, rfl⟩
                    · exact Or.inr ⟨rfl, rfl⟩
                    · exact (hne rfl).elim
                  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hAB⟩
                    · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hAB.symm⟩
                rw [hset, Finset.card_pair (fun h => hAB (Prod.mk.inj h).1)]
          _ = 2 * E2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro L₁ hL₁ L₂ hL₂ hne
        refine Finset.disjoint_left.mpr fun ⟨H₁, H₂⟩ h1 h2 => ?_
        simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
        have hH1m := (M.mem_slice_iff).mp h1.1.1.1
        have hH2m := (M.mem_slice_iff).mp h1.1.2.1
        have hL1m := (M.mem_slice_iff).mp (Finset.mem_filter.mp hL₁).1
        have hL2m := (M.mem_slice_iff).mp (Finset.mem_filter.mp hL₂).1
        rw [M.rk_botFlat, zero_add] at hH1m hH2m hL1m hL2m
        have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => h1.2 (M.eq_of_subset_of_rk_eq hH1m.1
          (by rw [← h]; exact Finset.inter_subset_right) (by omega))
        have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH1m.1 hH2m.1)
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
        have hge1 : 2 ≤ M.rk (H₁ ∩ H₂) := hL1m.2.2.2 ▸ M.rk_mono (Finset.subset_inter h1.1.1.2 h1.1.2.2)
        have e1 : L₁ = H₁ ∩ H₂ := M.eq_of_subset_of_rk_eq hL1m.1 (Finset.subset_inter h1.1.1.2 h1.1.2.2) (by omega)
        have e2 : L₂ = H₁ ∩ H₂ := M.eq_of_subset_of_rk_eq hL2m.1 (Finset.subset_inter h2.1.1.2 h2.1.2.2) (by omega)
        exact hne (e1.trans e2.symm)
    omega
  -- Step 2: Star-line injection `H ↦ L_H := M.cl Hᶜ` from `Stars` into `Ege3`!
  let starLine (H : Finset α) : Finset α := M.cl Hᶜ
  have hstar_props : ∀ H ∈ Stars,
      starLine H ∈ Ege3 ∧
      (nbhd H).card ≤ d3 (starLine H) ∧
      3 ≤ d3 (starLine H) ∧
      M.cl (starLine H)ᶜ = H := by
    intro H hH
    have hH3 := (Finset.mem_filter.mp hH).1
    have hdeg2 := (Finset.mem_filter.mp hH).2
    have hHm := (M.mem_slice_iff).mp hH3
    rw [M.rk_botFlat, zero_add] at hHm
    obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbhd H).card)
    have hXH3 := (Finset.mem_filter.mp hX).1
    have hYH3 := (Finset.mem_filter.mp hY).1
    have hXm := (M.mem_slice_iff).mp hXH3
    have hYm := (M.mem_slice_iff).mp hYH3
    rw [M.rk_botFlat, zero_add] at hXm hYm
    have hHc_sub_XY : Hᶜ ⊆ X ∩ Y := Finset.subset_inter (hadj_compl H hH3 X hXH3 hX) (hadj_compl H hH3 Y hYH3 hY)
    have hXY_ne : X ∩ Y ≠ X := fun h => hXY (M.eq_of_subset_of_rk_eq hXm.1 (by rw [← h]; exact Finset.inter_subset_right) (by omega))
    have hXY_lt := M.rk_lt_of_ssubset (M.isFlat_inter hXm.1 hYm.1)
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hXY_ne⟩)
    have hHc_ge2 := M.rk_compl_ge_two_of_isConnected hS hr hconn hHm.2.2.2
    have hHc_rk : M.rk Hᶜ = 2 := by have := M.rk_mono hHc_sub_XY; omega
    have hL_flat : M.IsFlat (starLine H) := M.isFlat_cl Hᶜ
    have hL_rk : M.rk (starLine H) = 2 := by rw [M.rk_cl, hHc_rk]
    have hL_L2 : starLine H ∈ L2 := (M.mem_slice_iff).mpr
      ⟨hL_flat, by rw [hbot]; exact Finset.empty_subset _, Finset.subset_univ _, by rw [M.rk_botFlat]; omega⟩
    have hnb_sub : nbhd H ⊆ H3.filter (fun K => starLine H ⊆ K) := fun K hK => by
      have hKH3 := (Finset.mem_filter.mp hK).1
      have hKm := (M.mem_slice_iff).mp hKH3
      exact Finset.mem_filter.mpr ⟨hKH3, M.cl_subset_of_isFlat hKm.1 (hadj_compl H hH3 K hKH3 hK)⟩
    have hdeg_le : (nbhd H).card ≤ d3 (starLine H) := Finset.card_le_card hnb_sub
    have hd3_ge3 : 3 ≤ d3 (starLine H) := by
      by_contra hlt
      have hd2 : d3 (starLine H) = 2 := by omega
      have hLE2 : starLine H ∈ E2 := Finset.mem_filter.mpr ⟨hL_L2, hd2⟩
      have hL_eq_XY : starLine H = X ∩ Y := by
        have hsub : starLine H ⊆ X ∩ Y := Finset.subset_inter
          ((Finset.mem_filter.mp (hnb_sub hX)).2) ((Finset.mem_filter.mp (hnb_sub hY)).2)
        have hge := hL_rk ▸ M.rk_mono hsub
        exact M.eq_of_subset_of_rk_eq hL_flat hsub (by omega)
      -- Now `H` and `Y` are two distinct neighbors of `X` in `G₂`, so `2 ≤ (nbhd X).card`, contradicting `hnoA`!
      have hH_nbX : H ∈ nbhd X := Finset.mem_filter.mpr
        ⟨hH3, (Finset.mem_filter.mp hX).2.1.symm, by rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hX).2.2⟩
      have hY_nbX : Y ∈ nbhd X := Finset.mem_filter.mpr ⟨hYH3, hXY.symm, hL_eq_XY ▸ hLE2⟩
      have hH_ne_Y : H ≠ Y := (Finset.mem_filter.mp hY).2.1.symm
      have hdegX : 2 ≤ (nbhd X).card := by
        have hsub : ({H, Y} : Finset (Finset α)) ⊆ nbhd X :=
          Finset.insert_subset hH_nbX (Finset.singleton_subset_iff.mpr hY_nbX)
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hH_ne_Y] at this
      exact hnoA H hH3 X hXH3 (Finset.mem_filter.mp hX).2.1.symm (Finset.mem_filter.mp hX).2.2 ⟨hdeg2, hdegX⟩
    have hL_Ege3 : starLine H ∈ Ege3 := Finset.mem_filter.mpr ⟨hL_L2, hd3_ge3⟩
    -- Recover `H = M.cl (starLine H)ᶜ` via connectedness!
    have hL_compl_sub : (starLine H)ᶜ ⊆ H := fun x hx => by
      by_contra hxH
      exact (Finset.mem_compl.mp hx) (M.subset_cl Hᶜ (Finset.mem_compl.mpr hxH))
    have hLc_rk : M.rk (starLine H)ᶜ = 3 := by
      have hle : M.rk (starLine H)ᶜ ≤ 3 := hHm.2.2.2 ▸ M.rk_mono hL_compl_sub
      have h1 : 1 ≤ (starLine H).card := by have := hL_rk ▸ M.rk_le_card (starLine H); omega
      have h2 : 1 ≤ (starLine H)ᶜ.card := by
        by_contra h0
        have he : (starLine H)ᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hu : starLine H = Finset.univ := by
          ext x; simp only [Finset.mem_univ, iff_true]; by_contra hx
          exact Finset.notMem_empty x (he ▸ Finset.mem_compl.mpr hx)
        have : M.rank = 2 := by unfold rank; rw [← hu, hL_rk]
        omega
      have hsep := hconn (starLine H) h1 h2
      omega
    have hrec : M.cl (starLine H)ᶜ = H :=
      M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hHm.1 hL_compl_sub)
        (by rw [M.rk_cl, hLc_rk, hHm.2.2.2])
    exact ⟨hL_Ege3, hdeg_le, hd3_ge3, hrec⟩
  have hstar_inj : Set.InjOn starLine (Stars : Set (Finset α)) := fun H₁ hH₁ H₂ hH₂ heq => by
    have r1 := (hstar_props H₁ hH₁).2.2.2
    have r2 := (hstar_props H₂ hH₂).2.2.2
    rw [← r1, ← r2, heq]
  set LS := Stars.image starLine
  have hLS_sub : LS ⊆ Ege3 := fun L hL => by
    rcases Finset.mem_image.mp hL with ⟨H, hH, rfl⟩
    exact (hstar_props H hH).1
  have hLS_card : LS.card = Stars.card := Finset.card_image_of_injOn hstar_inj
  -- Step 3: Express `z₂(M)` via contractions `si(M / p)` and apply Lemma 4.1 (`rank3_p1_with_u34_slack`)!
  have hz2_contr :
      M.zPoly.coeff 2 = (E2.card : ℤ) + (Ege3.card : ℤ) +
        ∑ p : α, (((M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).flats.filter
            (fun S => (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = 2)).card -
          ((M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).flats.filter
            (fun S => (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = 1)).card : ℤ) := by
    rw [M.zPoly_coeff_two (by omega), hr]
    simp only [show 4 - 2 = 2 by decide, show 4 - 3 = 1 by decide]
    have hL2_card : (M.slice M.botFlat Finset.univ 2).card = E2.card + Ege3.card := by
      have hd3_ge2 : ∀ L ∈ L2, 2 ≤ d3 L := fun L hL => by
        have hLm := (M.mem_slice_iff).mp hL
        rw [M.rk_botFlat, zero_add] at hLm
        have heq : H3.filter (fun H => L ⊆ H) = M.slice L Finset.univ 1 := by
          ext H; simp only [H3, Finset.mem_filter, mem_slice_iff, hbot, M.rk_empty, zero_add,
            Finset.empty_subset, Finset.subset_univ, true_and, hLm.2.2.2]; tauto
        rw [show d3 L = (M.slice L Finset.univ 1).card from congrArg Finset.card heq]
        exact M.card_slice_one_ge_two hLm.1 M.isFlat_univ (Finset.subset_univ L) (by change 2 ≤ M.rank - M.rk L; omega)
      have hpart : E2 ∪ Ege3 = L2 := by
        ext L; simp only [E2, Ege3, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun h => ?_⟩
        have h2 := hd3_ge2 L h
        by_cases he : d3 L = 2
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, by omega⟩
      have hdisj : Disjoint E2 Ege3 := Finset.disjoint_left.mpr fun L h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      change L2.card = E2.card + Ege3.card
      rw [← hpart, Finset.card_union_of_disjoint hdisj]
    rw [hL2_card, M.slice_one_eq_image_singleton_of_isSimple hS,
      Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [M.contractFlat_slice_card (M.isFlat_singleton_of_isSimple hS p) 2,
      M.contractFlat_slice_card (M.isFlat_singleton_of_isSimple hS p) 1]
  have hsum_R3 :
      2 * (∑ p : α, (((M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).flats.filter
            (fun S => (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = 2)).card -
          ((M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).flats.filter
            (fun S => (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = 1)).card : ℤ)) ≤
      (∑ p : α, ((M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).disjointLinePairs : ℤ)) +
        ((Finset.univ.filter isU34).card : ℤ) := by
    rw [Finset.mul_sum]
    have hUsum : ((Finset.univ.filter isU34).card : ℤ) =
        ∑ p : α, (if isU34 p then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hUsum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have hFp := M.isFlat_singleton_of_isSimple hS p
    have hNp_S := M.contractFlat_isSimple hFp
    have hNp_r : (M.contractFlat hFp).rank = 3 := by
      rw [M.contractFlat_rank hFp, hr, M.rk_singleton_of_isSimple hS p]
    have h := (M.contractFlat hFp).rank3_p1_with_u34_slack hNp_S hNp_r
    linarith
  -- Step 4: Assemble `4 * z₂ ≤ W₃² + 2 * U₄ ≤ W₃² + 2` via Eq. (7), `hhandshake`, and `hstar_props`!
  have hpart7 := M.hyperplane_pair_partition hS hr
  have h2ch : 2 * (Nat.choose H3.card 2 : ℤ) = (H3.card : ℤ) ^ 2 - (H3.card : ℤ) := by
    have hnat : 2 * Nat.choose H3.card 2 = H3.card * (H3.card - 1) := two_mul_choose_two H3.card
    by_cases h0 : H3.card = 0
    · rw [h0]; norm_num
    · have hz : ((2 * Nat.choose H3.card 2 : ℕ) : ℤ) = ((H3.card * (H3.card - 1) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ H3.card), Nat.cast_ofNat, Nat.cast_one] at hz
      linarith
  have hpart7_z : 2 * (E2.card : ℤ) + 2 * (∑ L ∈ Ege3, (Nat.choose (d3 L) 2 : ℤ)) +
      2 * (∑ p : α, ((M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).disjointLinePairs : ℤ)) ≤
      (H3.card : ℤ) ^ 2 - (H3.card : ℤ) := by
    have hq : ((E2.card + (∑ L ∈ Ege3, Nat.choose (d3 L) 2) +
        (∑ p : α, (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).disjointLinePairs) : ℕ) : ℤ) ≤
        (Nat.choose H3.card 2 : ℤ) := by exact_mod_cast hpart7
    simp only [Nat.cast_add, Nat.cast_sum] at hq
    linarith
  -- Split `Ege3` into `LS` and `Ege3 \ LS`!
  have hEge3_card : (Ege3.card : ℤ) = (Stars.card : ℤ) + ((Ege3 \ LS).card : ℤ) := by
    have h := Finset.card_sdiff_add_card_eq_card hLS_sub
    rw [hLS_card] at h; omega
  have hEge3_sum_split : ∑ L ∈ Ege3, (Nat.choose (d3 L) 2 : ℤ) =
      (∑ H ∈ Stars, (Nat.choose (d3 (starLine H)) 2 : ℤ)) +
      (∑ L ∈ Ege3 \ LS, (Nat.choose (d3 L) 2 : ℤ)) := by
    have hu : (Ege3 \ LS) ∪ LS = Ege3 := Finset.sdiff_union_of_subset hLS_sub
    conv_lhs => rw [← hu]
    rw [Finset.sum_union Finset.sdiff_disjoint, Finset.sum_image hstar_inj]
    ring
  have hrest_le : 4 * ((Ege3 \ LS).card : ℤ) ≤ 2 * ∑ L ∈ Ege3 \ LS, (Nat.choose (d3 L) 2 : ℤ) := by
    calc 4 * ((Ege3 \ LS).card : ℤ)
          = ∑ _L ∈ Ege3 \ LS, (4 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ Ege3 \ LS, 2 * (Nat.choose (d3 L) 2 : ℤ) := Finset.sum_le_sum fun L hL => by
            have hd3 : 3 ≤ d3 L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hL).1).2
            have hch : 3 ≤ Nat.choose (d3 L) 2 := by
              have hnat := two_mul_choose_two (d3 L)
              have h6 : 6 ≤ d3 L * (d3 L - 1) := by
                have h2 : 2 ≤ d3 L - 1 := by omega
                exact le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul hd3 h2)
              omega
            have : (3 : ℤ) ≤ (Nat.choose (d3 L) 2 : ℤ) := by exact_mod_cast hch
            linarith
      _ = 2 * ∑ L ∈ Ege3 \ LS, (Nat.choose (d3 L) 2 : ℤ) := by rw [Finset.mul_sum]
  -- Handshake + Star-line term bound:
  -- `(2 * |E₂| - |H3|) + 4 * |Stars| - 2 * ∑_{H ∈ Stars} C(d₃(starLine H), 2) ≤ 0`!
  have hstar_cancel :
      2 * (E2.card : ℤ) - (H3.card : ℤ) + 4 * (Stars.card : ℤ) -
        2 * ∑ H ∈ Stars, (Nat.choose (d3 (starLine H)) 2 : ℤ) ≤ 0 := by
    have hhs_z : 2 * (E2.card : ℤ) = ∑ H ∈ H3, ((nbhd H).card : ℤ) := by
      have : ((∑ H ∈ H3, (nbhd H).card : ℕ) : ℤ) = ((2 * E2.card : ℕ) : ℤ) := by exact_mod_cast hhandshake
      simpa [Nat.cast_sum] using this.symm
    have hdiff_H3 : 2 * (E2.card : ℤ) - (H3.card : ℤ) = ∑ H ∈ H3, (((nbhd H).card : ℤ) - 1) := by
      rw [hhs_z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiff_H3, ← Finset.sum_filter_add_sum_filter_not H3 (fun H => 2 ≤ (nbhd H).card)]
    have hnonstar_le : ∑ H ∈ H3.filter (fun H => ¬ 2 ≤ (nbhd H).card), (((nbhd H).card : ℤ) - 1) ≤ 0 := by
      refine Finset.sum_nonpos fun H hH => ?_
      have hlt : (nbhd H).card < 2 := by have := (Finset.mem_filter.mp hH).2; omega
      omega
    have hstar_le : (∑ H ∈ Stars, (((nbhd H).card : ℤ) - 1)) + 4 * (Stars.card : ℤ) -
        2 * ∑ H ∈ Stars, (Nat.choose (d3 (starLine H)) 2 : ℤ) ≤ 0 := by
      have hrew : (∑ H ∈ Stars, (((nbhd H).card : ℤ) - 1)) + 4 * (Stars.card : ℤ) -
          2 * ∑ H ∈ Stars, (Nat.choose (d3 (starLine H)) 2 : ℤ) =
          ∑ H ∈ Stars, (((nbhd H).card : ℤ) + 3 - 2 * (Nat.choose (d3 (starLine H)) 2 : ℤ)) := by
        have h4 : 4 * (Stars.card : ℤ) = ∑ _H ∈ Stars, (4 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [h4, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun H _ => by ring
      rw [hrew]
      refine Finset.sum_nonpos fun H hH => ?_
      obtain ⟨_, hd_le, hm3, _⟩ := hstar_props H hH
      set d : ℕ := (nbhd H).card
      set m : ℕ := d3 (starLine H)
      have h2ch_m : 2 * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
        have hnat : 2 * Nat.choose m 2 = m * (m - 1) := two_mul_choose_two m
        have hz : ((2 * Nat.choose m 2 : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_ofNat, Nat.cast_one] at hz
        exact hz
      rw [h2ch_m]
      have hd2 : 2 ≤ d := (Finset.mem_filter.mp hH).2
      have hmz : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
      have hdm : (d : ℤ) ≤ (m : ℤ) := by exact_mod_cast hd_le
      have hdz : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
      nlinarith only [hmz, hdm, hdz]
    linarith
  have hU4_z : ((Finset.univ.filter isU34).card : ℤ) ≤ 1 := by exact_mod_cast hU4
  have h4z2 : 4 * M.zPoly.coeff 2 ≤ (H3.card : ℤ) ^ 2 + 2 := by
    linarith [hz2_contr, hsum_R3, hpart7_z, hEge3_card, hEge3_sum_split, hrest_le, hstar_cancel, hU4_z]
  -- Upgrade `6 ≤ Δ₄` to `8 ≤ Δ₄` using `Δ₄ = W₃² - 4 (z₂ - 2) ≡ 0 or 1 (mod 4)`!
  rw [M.z1_eq_W3_of_isSimple hS hr]
  set W3 : ℤ := (H3.card : ℤ)
  set z2 : ℤ := M.zPoly.coeff 2
  have h6 : 6 ≤ W3 ^ 2 - 4 * (z2 - 2) := by linarith
  rcases Int.even_or_odd W3 with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk] at h6 ⊢
    have : (k + k) ^ 2 - 4 * (z2 - 2) = 4 * (k ^ 2 - z2 + 2) := by ring
    omega
  · rw [hk] at h6 ⊢
    have : (2 * k + 1) ^ 2 - 4 * (z2 - 2) = 4 * (k ^ 2 + k - z2 + 2) + 1 := by ring
    omega

/-! ### 3. Main Discriminant Theorem (Simple Rank 4 + Simplification Lift) -/

/-- **Main Discriminant Theorem on Simple Rank-4 Matroids:** Combines Section 5.1 (disconnected),
Case A (adjacent degree-`≥ 2` in `G₂`), Case B (`U₄ ≥ 2`), and Case C. -/
private lemma zPoly_rank4_disc_nonneg_of_isSimple (M : FinMatroid α) (hS : M.IsSimple)
    (hr : M.rank = 4) :
    0 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) ∧
    (M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 ↔ M.IsRank4DoubleUniform) ∧
    (M.IsConnected → 8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2)) := by
  by_cases hconn : M.IsConnected
  · -- Connected case: prove `8 ≤ Δ₄(M)`, which immediately implies `0 ≤ Δ₄(M)` and `Δ₄(M) ≠ 0`
    -- (and `¬ M.IsRank4DoubleUniform`, since `M.IsRank4DoubleUniform → Δ₄ = 0`!).
    have hge8 : 8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) := by
      set H3 := M.slice M.botFlat Finset.univ 3
      set L2 := M.slice M.botFlat Finset.univ 2
      let d3 (L : Finset α) : ℕ := (H3.filter (fun H => L ⊆ H)).card
      set E2 := L2.filter (fun L => d3 L = 2)
      let nbhd (H : Finset α) : Finset (Finset α) := H3.filter (fun H' => H' ≠ H ∧ H ∩ H' ∈ E2)
      let isU34 (p : α) : Prop :=
        Fintype.card (M.CoverAtom {p}) = 4 ∧
        ∀ S : Finset (M.CoverAtom {p}),
          (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).rk S = min 3 S.card
      by_cases hA : ∃ H₁ ∈ H3, ∃ H₂ ∈ H3, H₁ ≠ H₂ ∧ H₁ ∩ H₂ ∈ E2 ∧
          2 ≤ (nbhd H₁).card ∧ 2 ≤ (nbhd H₂).card
      · rcases hA with ⟨H₁, hH1, H₂, hH2, hne, h12E2, hd1, hd2⟩
        have hH1m := (M.mem_slice_iff).mp hH1
        have hH2m := (M.mem_slice_iff).mp hH2
        have hLm := (M.mem_slice_iff).mp (Finset.mem_filter.mp h12E2).1
        rw [M.rk_botFlat, zero_add] at hH1m hH2m hLm
        have hU12 := M.union_eq_univ_of_d3_eq_two hS hr hLm.1 hLm.2.2.2 hH1m.1 hH2m.1
          hH1m.2.2.2 hH2m.2.2.2 Finset.inter_subset_left Finset.inter_subset_right hne
          (Finset.mem_filter.mp h12E2).2
        have hrk_compl2 : ∀ H ∈ H3, 2 ≤ (nbhd H).card → M.rk Hᶜ = 2 := by
          intro H hH hdeg
          have hHm := (M.mem_slice_iff).mp hH
          rw [M.rk_botFlat, zero_add] at hHm
          obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbhd H).card)
          have hXH3 := (Finset.mem_filter.mp hX).1
          have hYH3 := (Finset.mem_filter.mp hY).1
          have hXm := (M.mem_slice_iff).mp hXH3
          have hYm := (M.mem_slice_iff).mp hYH3
          rw [M.rk_botFlat, zero_add] at hXm hYm
          have hHX_sub : Hᶜ ⊆ X := by
            have hLxm := (M.mem_slice_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hX).2.2).1
            rw [M.rk_botFlat, zero_add] at hLxm
            have hUX := M.union_eq_univ_of_d3_eq_two hS hr hLxm.1 hLxm.2.2.2 hHm.1 hXm.1
              hHm.2.2.2 hXm.2.2.2 Finset.inter_subset_left Finset.inter_subset_right
              (Finset.mem_filter.mp hX).2.1.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hX).2.2).2
            intro x hx; rcases Finset.mem_union.mp (hUX ▸ Finset.mem_univ x) with h | h
            · exact ((Finset.mem_compl.mp hx) h).elim
            · exact h
          have hHY_sub : Hᶜ ⊆ Y := by
            have hLym := (M.mem_slice_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hY).2.2).1
            rw [M.rk_botFlat, zero_add] at hLym
            have hUY := M.union_eq_univ_of_d3_eq_two hS hr hLym.1 hLym.2.2.2 hHm.1 hYm.1
              hHm.2.2.2 hYm.2.2.2 Finset.inter_subset_left Finset.inter_subset_right
              (Finset.mem_filter.mp hY).2.1.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hY).2.2).2
            intro x hx; rcases Finset.mem_union.mp (hUY ▸ Finset.mem_univ x) with h | h
            · exact ((Finset.mem_compl.mp hx) h).elim
            · exact h
          have hXY_ne : X ∩ Y ≠ X := fun h => hXY (M.eq_of_subset_of_rk_eq hXm.1
            (by rw [← h]; exact Finset.inter_subset_right) (by omega))
          have hXY_lt := M.rk_lt_of_ssubset (M.isFlat_inter hXm.1 hYm.1)
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hXY_ne⟩)
          have hge2 := M.rk_compl_ge_two_of_isConnected hS hr hconn hHm.2.2.2
          have hle := M.rk_mono (Finset.subset_inter hHX_sub hHY_sub)
          omega
        exact M.disc_caseA_ge_eight hS hr hconn hH1m.1 hH2m.1 hH1m.2.2.2 hH2m.2.2.2
          hU12 hLm.2.2.2 (hrk_compl2 H₁ hH1 hd1) (hrk_compl2 H₂ hH2 hd2)
      · by_cases hB : 2 ≤ (Finset.univ.filter isU34).card
        · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter isU34).card)
          exact M.disc_caseB_ge_eight hS hr hpq (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        · have hnoA' : ∀ H₁ ∈ H3, ∀ H₂ ∈ H3, H₁ ≠ H₂ → H₁ ∩ H₂ ∈ E2 →
              ¬ (2 ≤ (nbhd H₁).card ∧ 2 ≤ (nbhd H₂).card) := by
            intro H₁ h1 H₂ h2 hne hE2 hboth
            exact hA ⟨H₁, h1, H₂, h2, hne, hE2, hboth.1, hboth.2⟩
          exact M.disc_caseC_ge_eight hS hr hconn hnoA' (show (Finset.univ.filter isU34).card ≤ 1 by omega)
    refine ⟨by linarith, ⟨fun h0 => by linarith, fun hdu => ?_⟩, fun _ => hge8⟩
    have h0 := M.disc_eq_zero_of_isRank4DoubleUniform_of_isSimple hS hr hdu
    linarith
  · obtain ⟨hnn, hiff⟩ := M.disc_disconnected_of_isSimple hS hr hconn
    exact ⟨hnn, hiff, fun hc => (hconn hc).elim⟩

/-- **Main Discriminant Theorem (`zPoly_rank4_disc_nonneg`):** For every finite matroid `M`
(simple or non-simple) of rank `4`, `0 ≤ Δ₄(M)`, `Δ₄(M) = 0 ↔ M.IsRank4DoubleUniform`, and
`M.IsConnected → 8 ≤ Δ₄(M)`. -/
theorem zPoly_rank4_disc_nonneg_proof (M : FinMatroid α) (hr : M.rank = 4) :
    0 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) ∧
    (M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2) = 0 ↔ M.IsRank4DoubleUniform) ∧
    (M.IsConnected → 8 ≤ M.zPoly.coeff 1 ^ 2 - 4 * (M.zPoly.coeff 2 - 2)) := by
  have h := M.simplify.zPoly_rank4_disc_nonneg_of_isSimple M.simplify_isSimple (by rw [M.simplify_rank, hr])
  rw [M.simplify_zPoly, M.simplify_isRank4DoubleUniform_iff] at h
  exact ⟨h.1, h.2.1, fun hc => h.2.2 (M.simplify_isConnected (by omega) hc)⟩

end ZmRank5RealRoots.FinMatroid
