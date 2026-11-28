module

public import ZmRank5RealRoots.Rank3Base

/-!
# Proposition 4.1: Exact Line-Plane Incidence Injection for `𝒰₄(M)`

Proves in ~200 lines of pure `ℚ`-linear algebra over `FinMatroid`:
For every simple rank-5 matroid `M`, the line-plane incidence matrix
`B ∈ {0, 1}^{𝒰₄(M) × 𝒫₃(M)}` (`B_{L, P} = 1 ↔ L ⊆ P`) has linearly independent rows over `ℚ`,
yielding `|𝒰₄(M)| ≤ |𝒫₃(M)|` (`rank5_u4_le_p3`).
-/

@[expose] public section

open scoped BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section Prop41

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Planes (rank-3 flats) of `M` containing `L`. -/
noncomputable def planesAbove (M : FinMatroid α) (L : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)

/-- Hyperplanes (rank-4 flats) of `M` containing `F`. -/
noncomputable def hypsAbove (M : FinMatroid α) (F : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => M.rk H = 4 ∧ F ⊆ H)

/-- `𝒰₄(M)`: lines `L` with `si(M / L) ≅ U_{3, 4}` (equivalently `d₃(L) = 4` and `d₄(L) = 6`). -/
noncomputable def u4Set (M : FinMatroid α) : Finset (Finset α) :=
  M.flats.filter (fun L => M.rk L = 2 ∧
    (planesAbove M L).card = 4 ∧ (hypsAbove M L).card = 6)

/-- `𝒫₃(M)`: planes `P` contained in exactly `3` hyperplanes (`d₄(P) = 3`). -/
noncomputable def p3Set (M : FinMatroid α) : Finset (Finset α) :=
  M.flats.filter (fun P => M.rk P = 3 ∧ (hypsAbove M P).card = 3)

/-- Closure of the union of a finite collection of sets. -/
noncomputable def flatJoin (M : FinMatroid α) (e : Finset (Finset α)) : Finset α :=
  M.cl (e.biUnion id)

lemma flatJoin_pair (M : FinMatroid α) (P₁ P₂ : Finset α) :
    flatJoin M ({P₁, P₂} : Finset (Finset α)) = M.cl (P₁ ∪ P₂) := by
  simp [flatJoin]

lemma mem_planesAbove_iff (M : FinMatroid α) {L P : Finset α} :
    P ∈ planesAbove M L ↔ M.IsFlat P ∧ M.rk P = 3 ∧ L ⊆ P := by
  simp [planesAbove, M.mem_flats_iff]

lemma mem_hypsAbove_iff (M : FinMatroid α) {F H : Finset α} :
    H ∈ hypsAbove M F ↔ M.IsFlat H ∧ M.rk H = 4 ∧ F ⊆ H := by
  simp [hypsAbove, M.mem_flats_iff]

lemma mem_u4Set_iff (M : FinMatroid α) {L : Finset α} :
    L ∈ u4Set M ↔ M.IsFlat L ∧ M.rk L = 2 ∧
      (planesAbove M L).card = 4 ∧ (hypsAbove M L).card = 6 := by
  simp [u4Set, M.mem_flats_iff]

lemma mem_p3Set_iff (M : FinMatroid α) {P : Finset α} :
    P ∈ p3Set M ↔ M.IsFlat P ∧ M.rk P = 3 ∧ (hypsAbove M P).card = 3 := by
  simp [p3Set, M.mem_flats_iff]

lemma inter_eq_of_mem_planesAbove (M : FinMatroid α) {L P₁ P₂ : Finset α}
    (hL : M.IsFlat L) (hrL : M.rk L = 2)
    (hP₁ : P₁ ∈ planesAbove M L) (hP₂ : P₂ ∈ planesAbove M L) (hne : P₁ ≠ P₂) :
    P₁ ∩ P₂ = L := by
  have hp1 := (mem_planesAbove_iff M).mp hP₁
  have hp2 := (mem_planesAbove_iff M).mp hP₂
  have hsub : L ⊆ P₁ ∩ P₂ := Finset.subset_inter hp1.2.2 hp2.2.2
  have hflat : M.IsFlat (P₁ ∩ P₂) := M.isFlat_inter hp1.1 hp2.1
  have hne1 : P₁ ∩ P₂ ≠ P₁ := by
    intro heq
    have h12 : P₁ ⊆ P₂ := by rw [← heq]; exact Finset.inter_subset_right
    exact hne (M.eq_of_subset_of_rk_eq hp1.1 h12 (by omega))
  have hlt : M.rk (P₁ ∩ P₂) < 3 := by
    have := M.rk_lt_of_ssubset hflat (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
    omega
  have hge : 2 ≤ M.rk (P₁ ∩ P₂) := hrL ▸ M.rk_mono hsub
  exact (M.eq_of_subset_of_rk_eq hL hsub (by omega)).symm

lemma cl_insert_eq_of_mem_planesAbove (M : FinMatroid α) {L P : Finset α} {x : α}
    (hL : M.IsFlat L) (hrL : M.rk L = 2)
    (hP : P ∈ planesAbove M L) (hxP : x ∈ P) (hxL : x ∉ L) :
    M.cl (insert x L) = P := by
  have hp := (mem_planesAbove_iff M).mp hP
  have hsub : M.cl (insert x L) ⊆ P := M.cl_subset_of_isFlat hp.1 (Finset.insert_subset hxP hp.2.2)
  have hrk : M.rk (M.cl (insert x L)) = 3 := by
    rw [M.rk_cl_insert_eq_succ hL hxL, hrL]
  exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub (by omega)

lemma cl_union_mem_hypsAbove (M : FinMatroid α) {L P₁ P₂ : Finset α}
    (hL : M.IsFlat L) (hrL : M.rk L = 2)
    (hP₁ : P₁ ∈ planesAbove M L) (hP₂ : P₂ ∈ planesAbove M L) (hne : P₁ ≠ P₂) :
    M.cl (P₁ ∪ P₂) ∈ hypsAbove M L := by
  have hp1 := (mem_planesAbove_iff M).mp hP₁
  have hp2 := (mem_planesAbove_iff M).mp hP₂
  have hnot : ¬ (P₂ ⊆ P₁) := fun hsub =>
    hne (M.eq_of_subset_of_rk_eq hp2.1 hsub (by omega)).symm
  obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot
  have hxL : x ∉ L := fun h => hx1 (hp1.2.2 h)
  have hP₂_eq : M.cl (insert x L) = P₂ := cl_insert_eq_of_mem_planesAbove M hL hrL hP₂ hx2 hxL
  have hP₂_sub : P₂ ⊆ M.cl (insert x P₁) := by
    rw [← hP₂_eq]
    exact M.cl_subset_of_isFlat (M.isFlat_cl _)
      (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x P₁))
        (hp1.2.2.trans ((Finset.subset_insert x P₁).trans (M.subset_cl _))))
  have hcl_eq : M.cl (P₁ ∪ P₂) = M.cl (insert x P₁) := by
    apply Finset.Subset.antisymm
    · exact M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.union_subset ((Finset.subset_insert x P₁).trans (M.subset_cl _)) hP₂_sub)
    · exact M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (Finset.mem_union_right P₁ hx2))
          (Finset.subset_union_left.trans (M.subset_cl _)))
  refine (mem_hypsAbove_iff M).mpr ⟨M.isFlat_cl _, ?_, ?_⟩
  · rw [hcl_eq, M.rk_cl_insert_eq_succ hp1.1 hx1, hp1.2.1]
  · exact hp1.2.2.trans (Finset.subset_union_left.trans (M.subset_cl _))

lemma image_flatJoin_eq_hypsAbove (M : FinMatroid α) {L : Finset α}
    (hL : M.IsFlat L) (hrL : M.rk L = 2) :
    ((planesAbove M L).powersetCard 2).image (flatJoin M) = hypsAbove M L := by
  ext H
  simp only [Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨e, ⟨hesub, hcard⟩, rfl⟩
    obtain ⟨P₁, P₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have hP₁ : P₁ ∈ planesAbove M L := hesub (Finset.mem_insert_self P₁ {P₂})
    have hP₂ : P₂ ∈ planesAbove M L := hesub (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))
    rw [flatJoin_pair]
    exact cl_union_mem_hypsAbove M hL hrL hP₁ hP₂ hne
  · intro hH
    have hh := (mem_hypsAbove_iff M).mp hH
    have h2 := M.card_slice_one_ge_two hL hh.1 hh.2.2 (by omega)
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.slice L H 1).card)
    have hp1 := (M.mem_slice_iff).mp hP₁
    have hp2 := (M.mem_slice_iff).mp hP₂
    have hP₁_pl : P₁ ∈ planesAbove M L := (mem_planesAbove_iff M).mpr ⟨hp1.1, by omega, hp1.2.1⟩
    have hP₂_pl : P₂ ∈ planesAbove M L := (mem_planesAbove_iff M).mpr ⟨hp2.1, by omega, hp2.2.1⟩
    have hjoin := cl_union_mem_hypsAbove M hL hrL hP₁_pl hP₂_pl hne
    have hjoin_sub : M.cl (P₁ ∪ P₂) ⊆ H :=
      M.cl_subset_of_isFlat hh.1 (Finset.union_subset hp1.2.2.1 hp2.2.2.1)
    have hjoin_eq : M.cl (P₁ ∪ P₂) = H :=
      M.eq_of_subset_of_rk_eq ((mem_hypsAbove_iff M).mp hjoin).1 hjoin_sub
        (by rw [((mem_hypsAbove_iff M).mp hjoin).2.1, hh.2.1])
    refine ⟨{P₁, P₂}, ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hP
      · exact hP₁_pl
      · rw [Finset.mem_singleton.mp hP]; exact hP₂_pl
    · rw [flatJoin_pair, hjoin_eq]

lemma flatJoin_injOn_of_mem_u4 (M : FinMatroid α) {L : Finset α} (hL : L ∈ u4Set M) :
    Set.InjOn (flatJoin M) ↑((planesAbove M L).powersetCard 2) := by
  have hu := (mem_u4Set_iff M).mp hL
  rw [← Finset.card_image_iff, image_flatJoin_eq_hypsAbove M hu.1 hu.2.1,
    Finset.card_powersetCard, hu.2.2.1, hu.2.2.2]
  rfl

lemma u4_hyp_planes_eq_pair (M : FinMatroid α) {L H : Finset α}
    (hL : L ∈ u4Set M) (hH : H ∈ hypsAbove M L) :
    ∃ P₁ P₂ : Finset α, P₁ ∈ planesAbove M L ∧ P₂ ∈ planesAbove M L ∧ P₁ ≠ P₂ ∧
      (planesAbove M L).filter (fun P => P ⊆ H) = {P₁, P₂} ∧ H = P₁ ∪ P₂ := by
  have hu := (mem_u4Set_iff M).mp hL
  have hh := (mem_hypsAbove_iff M).mp hH
  have himg := image_flatJoin_eq_hypsAbove M hu.1 hu.2.1
  have hinj := flatJoin_injOn_of_mem_u4 M hL
  have hH_im : H ∈ ((planesAbove M L).powersetCard 2).image (flatJoin M) := himg.symm ▸ hH
  obtain ⟨e, he, hjeq⟩ := Finset.mem_image.mp hH_im
  have he' := Finset.mem_powersetCard.mp he
  obtain ⟨P₁, P₂, hne, rfl⟩ := Finset.card_eq_two.mp he'.2
  have hP₁ : P₁ ∈ planesAbove M L := he'.1 (Finset.mem_insert_self P₁ {P₂})
  have hP₂ : P₂ ∈ planesAbove M L := he'.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))
  have hHeq : M.cl (P₁ ∪ P₂) = H := by rw [← flatJoin_pair, hjeq]
  have hP₁H : P₁ ⊆ H := hHeq ▸ (Finset.subset_union_left.trans (M.subset_cl _))
  have hP₂H : P₂ ⊆ H := hHeq ▸ (Finset.subset_union_right.trans (M.subset_cl _))
  have hfilt : (planesAbove M L).filter (fun P => P ⊆ H) = {P₁, P₂} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hP_pl, hPH⟩
      by_cases h1 : P = P₁
      · exact Or.inl h1
      · right
        have hjoin1P : flatJoin M {P₁, P} = H := by
          rw [flatJoin_pair]
          have hj := cl_union_mem_hypsAbove M hu.1 hu.2.1 hP₁ hP_pl (Ne.symm h1)
          have hsub := M.cl_subset_of_isFlat hh.1 (Finset.union_subset hP₁H hPH)
          exact M.eq_of_subset_of_rk_eq ((mem_hypsAbove_iff M).mp hj).1 hsub
            (by rw [((mem_hypsAbove_iff M).mp hj).2.1, hh.2.1])
        have hmem1P : ({P₁, P} : Finset (Finset α)) ∈ (planesAbove M L).powersetCard 2 := by
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (Ne.symm h1)⟩
          intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQ
          · exact hP₁
          · rw [Finset.mem_singleton.mp hQ]; exact hP_pl
        have hseteq : ({P₁, P} : Finset (Finset α)) = {P₁, P₂} :=
          hinj hmem1P he (hjoin1P.trans hjeq.symm)
        have hPmem : P ∈ ({P₁, P₂} : Finset (Finset α)) := by
          rw [← hseteq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self P)
        rcases Finset.mem_insert.mp hPmem with h | h
        · exact (h1 h).elim
        · exact Finset.mem_singleton.mp h
    · rintro (rfl | rfl)
      · exact ⟨hP₁, hP₁H⟩
      · exact ⟨hP₂, hP₂H⟩
  have hunion : H = P₁ ∪ P₂ := by
    apply Finset.Subset.antisymm
    · intro x hxH
      by_cases hxL : x ∈ L
      · exact Finset.mem_union_left P₂ (((mem_planesAbove_iff M).mp hP₁).2.2 hxL)
      · let Px := M.cl (insert x L)
        have hPx_pl : Px ∈ planesAbove M L := (mem_planesAbove_iff M).mpr
          ⟨M.isFlat_cl _, by rw [M.rk_cl_insert_eq_succ hu.1 hxL, hu.2.1],
           (Finset.subset_insert x L).trans (M.subset_cl _)⟩
        have hPx_H : Px ⊆ H := M.cl_subset_of_isFlat hh.1 (Finset.insert_subset hxH hh.2.2)
        have hPx_mem : Px ∈ ({P₁, P₂} : Finset (Finset α)) := by
          rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hPx_pl, hPx_H⟩
        have hxPx : x ∈ Px := M.subset_cl _ (Finset.mem_insert_self x L)
        rcases Finset.mem_insert.mp hPx_mem with h1 | h2
        · exact Finset.mem_union_left P₂ (h1 ▸ hxPx)
        · exact Finset.mem_union_right P₁ ((Finset.mem_singleton.mp h2) ▸ hxPx)
    · exact Finset.union_subset hP₁H hP₂H
  exact ⟨P₁, P₂, hP₁, hP₂, hne, hfilt, hunion⟩

lemma u4_plane_mem_p3Set (M : FinMatroid α) {L P : Finset α}
    (hL : L ∈ u4Set M) (hP : P ∈ planesAbove M L) :
    P ∈ p3Set M := by
  have hu := (mem_u4Set_iff M).mp hL
  have hp := (mem_planesAbove_iff M).mp hP
  have hinj := flatJoin_injOn_of_mem_u4 M hL
  have himg : ((planesAbove M L).erase P).image (fun Q => M.cl (P ∪ Q)) = hypsAbove M P := by
    ext H
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨Q, ⟨hne, hQ_pl⟩, rfl⟩
      have hH := cl_union_mem_hypsAbove M hu.1 hu.2.1 hP hQ_pl (Ne.symm hne)
      have hh := (mem_hypsAbove_iff M).mp hH
      exact (mem_hypsAbove_iff M).mpr
        ⟨hh.1, hh.2.1, Finset.subset_union_left.trans (M.subset_cl _)⟩
    · intro hH
      have hh := (mem_hypsAbove_iff M).mp hH
      have hH_L : H ∈ hypsAbove M L := (mem_hypsAbove_iff M).mpr ⟨hh.1, hh.2.1, hp.2.2.trans hh.2.2⟩
      obtain ⟨P₁, P₂, hP₁, hP₂, hne12, hfilt, hunion⟩ := u4_hyp_planes_eq_pair M hL hH_L
      have hPmem : P ∈ ({P₁, P₂} : Finset (Finset α)) := by
        rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hP, hh.2.2⟩
      have hcl_eq : M.cl (P₁ ∪ P₂) = H := by
        rw [← hunion]
        exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hh.1 Finset.Subset.rfl)
          (M.rk_cl H)
      rcases Finset.mem_insert.mp hPmem with rfl | h2
      · exact ⟨P₂, ⟨hne12.symm, hP₂⟩, hcl_eq⟩
      · rw [Finset.mem_singleton.mp h2]
        exact ⟨P₁, ⟨hne12, hP₁⟩, by rw [Finset.union_comm]; exact hcl_eq⟩
  have hinjQ : Set.InjOn (fun Q => M.cl (P ∪ Q)) ↑((planesAbove M L).erase P) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    have h1 := Finset.mem_erase.mp hQ₁
    have h2 := Finset.mem_erase.mp hQ₂
    have hm1 : ({P, Q₁} : Finset (Finset α)) ∈ (planesAbove M L).powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair h1.1.symm⟩
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hP
      · rw [Finset.mem_singleton.mp hR]; exact h1.2
    have hm2 : ({P, Q₂} : Finset (Finset α)) ∈ (planesAbove M L).powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair h2.1.symm⟩
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hP
      · rw [Finset.mem_singleton.mp hR]; exact h2.2
    have hpeq : ({P, Q₁} : Finset (Finset α)) = {P, Q₂} :=
      hinj hm1 hm2 (by rw [flatJoin_pair, flatJoin_pair]; exact heq)
    have hmem : Q₁ ∈ ({P, Q₂} : Finset (Finset α)) := by
      rw [← hpeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Q₁)
    rcases Finset.mem_insert.mp hmem with h | h
    · exact (h1.1 h).elim
    · exact Finset.mem_singleton.mp h
  refine (mem_p3Set_iff M).mpr ⟨hp.1, hp.2.1, ?_⟩
  rw [← himg, Finset.card_image_of_injOn hinjQ, Finset.card_erase_of_mem hP, hu.2.2.1]

/-- **Proposition 4.1 (Linear Independence over `ℚ`):** For any simple rank-5 matroid `M`, the
incidence rows `B_{L, P} = 1_{L ⊆ P}` (`L ∈ 𝒰₄(M)`, `P ∈ 𝒫₃(M)`) are linearly independent over `ℚ`. -/
theorem u4_incidence_linearIndependent (M : FinMatroid α) (hS : M.IsSimple) (_hr : M.rank = 5) :
    LinearIndependent ℚ
      (fun (L : {L // L ∈ u4Set M}) (P : {P // P ∈ p3Set M}) =>
        if L.1 ⊆ P.1 then (1 : ℚ) else 0) := by
  rw [Fintype.linearIndependent_iff]
  intro u hu
  let w : Finset α → ℚ := fun L => if h : L ∈ u4Set M then u ⟨L, h⟩ else 0
  -- Step 1: ∑_{L ∈ U4, L ⊆ P} w L = 0 for EVERY rank-3 flat P.
  have hplane0 : ∀ P ∈ M.flats.filter (fun P => M.rk P = 3),
      ∑ L ∈ u4Set M, (if L ⊆ P then w L else 0) = 0 := by
    intro P hP
    by_cases hP3 : P ∈ p3Set M
    · have hp := congrFun hu ⟨P, hP3⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
      rw [← Finset.sum_coe_sort (u4Set M) (fun L => if L ⊆ P then w L else 0)]
      convert hp using 1
      refine Finset.sum_congr rfl fun L _ => ?_
      simp [w, L.2]
    · refine Finset.sum_eq_zero fun L hL => ?_
      split_ifs with hLP
      · have hp := Finset.mem_filter.mp hP
        have hP_pl : P ∈ planesAbove M L :=
          (mem_planesAbove_iff M).mpr ⟨(M.mem_flats_iff).mp hp.1, hp.2, hLP⟩
        exact (hP3 (u4_plane_mem_p3Set M hL hP_pl)).elim
      · rfl
  -- Step 2: ∑_{L ∈ U4} w L = 0.
  have hglobal0 : ∑ L ∈ u4Set M, w L = 0 := by
    have h4 : (4 : ℚ) * ∑ L ∈ u4Set M, w L = 0 := by
      calc (4 : ℚ) * ∑ L ∈ u4Set M, w L
            = ∑ L ∈ u4Set M, ((planesAbove M L).card : ℚ) * w L := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun L hL => ?_
              rw [((mem_u4Set_iff M).mp hL).2.2.1]; norm_num
          _ = ∑ L ∈ u4Set M, ∑ P ∈ M.flats.filter (fun P => M.rk P = 3),
                (if L ⊆ P then w L else 0) := by
              refine Finset.sum_congr rfl fun L _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              have hset : (M.flats.filter (fun P => M.rk P = 3)).filter (fun P => L ⊆ P) = planesAbove M L := by
                ext P; simp [planesAbove, and_assoc]
              rw [hset]
          _ = ∑ P ∈ M.flats.filter (fun P => M.rk P = 3),
                ∑ L ∈ u4Set M, (if L ⊆ P then w L else 0) := Finset.sum_comm
          _ = 0 := Finset.sum_eq_zero hplane0
    linarith
  -- Step 3: ∑_{L ∈ U4, L ⊆ H} w L = 0 for EVERY rank-4 flat H.
  have hhyp0 : ∀ H ∈ M.flats.filter (fun H => M.rk H = 4),
      ∑ L ∈ u4Set M, (if L ⊆ H then w L else 0) = 0 := by
    intro H hH
    have hh := Finset.mem_filter.mp hH
    have hHflat : M.IsFlat H := (M.mem_flats_iff).mp hh.1
    have h2 : (2 : ℚ) * ∑ L ∈ u4Set M, (if L ⊆ H then w L else 0) = 0 := by
      calc (2 : ℚ) * ∑ L ∈ u4Set M, (if L ⊆ H then w L else 0)
            = ∑ L ∈ u4Set M,
                (((M.flats.filter (fun P => M.rk P = 3 ∧ P ⊆ H)).filter (fun P => L ⊆ P)).card : ℚ) * w L := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun L hL => ?_
              by_cases hLH : L ⊆ H
              · simp only [hLH, ↓reduceIte]
                have hHL : H ∈ hypsAbove M L := (mem_hypsAbove_iff M).mpr ⟨hHflat, hh.2, hLH⟩
                obtain ⟨P₁, P₂, _, _, hne, hfilt, _⟩ := u4_hyp_planes_eq_pair M hL hHL
                have hset : (M.flats.filter (fun P => M.rk P = 3 ∧ P ⊆ H)).filter (fun P => L ⊆ P) =
                    (planesAbove M L).filter (fun P => P ⊆ H) := by
                  ext P; simp [planesAbove]; tauto
                rw [hset, hfilt, Finset.card_pair hne]; norm_num
              · simp only [hLH, ↓reduceIte, mul_zero]
                have hempty : (M.flats.filter (fun P => M.rk P = 3 ∧ P ⊆ H)).filter (fun P => L ⊆ P) = ∅ := by
                  ext P
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro h1 hLP
                  exact hLH (hLP.trans h1.2.2)
                rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
          _ = ∑ L ∈ u4Set M, ∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ P ⊆ H),
                (if L ⊆ P then w L else 0) := by
              refine Finset.sum_congr rfl fun L _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ P ⊆ H),
                ∑ L ∈ u4Set M, (if L ⊆ P then w L else 0) := Finset.sum_comm
          _ = 0 := by
              refine Finset.sum_eq_zero fun P hP => ?_
              have hp := Finset.mem_filter.mp hP
              exact hplane0 P (Finset.mem_filter.mpr ⟨hp.1, hp.2.1⟩)
    linarith
  -- Step 4: Pointwise isolation for arbitrary L₀ ∈ U4.
  intro L₀
  have hL₀ := L₀.2
  have hu0 := (mem_u4Set_iff M).mp hL₀
  have hcomb :
      (∑ H ∈ hypsAbove M L₀.1, ∑ L ∈ u4Set M, (if L ⊆ H then w L else 0)) -
      2 * (∑ P ∈ planesAbove M L₀.1, ∑ L ∈ u4Set M, (if L ⊆ P then w L else 0)) = 0 := by
    have h1 : ∑ H ∈ hypsAbove M L₀.1, ∑ L ∈ u4Set M, (if L ⊆ H then w L else 0) = 0 := by
      refine Finset.sum_eq_zero fun H hH => ?_
      have hh := (mem_hypsAbove_iff M).mp hH
      exact hhyp0 H (Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hh.1, hh.2.1⟩)
    have h2 : ∑ P ∈ planesAbove M L₀.1, ∑ L ∈ u4Set M, (if L ⊆ P then w L else 0) = 0 := by
      refine Finset.sum_eq_zero fun P hP => ?_
      have hp := (mem_planesAbove_iff M).mp hP
      exact hplane0 P (Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hp.1, hp.2.1⟩)
    rw [h1, h2]; ring
  have hswap :
      (∑ H ∈ hypsAbove M L₀.1, ∑ L ∈ u4Set M, (if L ⊆ H then w L else 0)) -
      2 * (∑ P ∈ planesAbove M L₀.1, ∑ L ∈ u4Set M, (if L ⊆ P then w L else 0)) =
      ∑ L ∈ u4Set M,
        ((((hypsAbove M L₀.1).filter (fun H => L ⊆ H)).card : ℚ) -
          2 * (((planesAbove M L₀.1).filter (fun P => L ⊆ P)).card : ℚ)) * w L := by
    rw [Finset.sum_comm (s := hypsAbove M L₀.1), Finset.sum_comm (s := planesAbove M L₀.1),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Compute exact coefficient for every L ∈ u4Set M: -2 if L = L₀.1, else +1!
  have hcoeff : ∀ L ∈ u4Set M,
      (((hypsAbove M L₀.1).filter (fun H => L ⊆ H)).card : ℚ) -
        2 * (((planesAbove M L₀.1).filter (fun P => L ⊆ P)).card : ℚ) =
      if L = L₀.1 then -2 else 1 := by
    intro L hL
    have huL := (mem_u4Set_iff M).mp hL
    by_cases hEq : L = L₀.1
    · rw [hEq]; simp only [↓reduceIte]
      have hH_all : (hypsAbove M L₀.1).filter (fun H => L₀.1 ⊆ H) = hypsAbove M L₀.1 :=
        Finset.filter_true_of_mem fun H hH => ((mem_hypsAbove_iff M).mp hH).2.2
      have hP_all : (planesAbove M L₀.1).filter (fun P => L₀.1 ⊆ P) = planesAbove M L₀.1 :=
        Finset.filter_true_of_mem fun P hP => ((mem_planesAbove_iff M).mp hP).2.2
      rw [hH_all, hP_all, hu0.2.2.1, hu0.2.2.2]
      norm_num
    · simp only [hEq, ↓reduceIte]
      by_cases hexP : ∃ P ∈ planesAbove M L₀.1, L ⊆ P
      · obtain ⟨P, hP_pl, hLP⟩ := hexP
        have hP_filt : (planesAbove M L₀.1).filter (fun Q => L ⊆ Q) = {P} := by
          ext Q
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hQ_pl, hLQ⟩
            by_contra hneQP
            have hinter := inter_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hQ_pl hP_pl hneQP
            have hLL₀ : L ⊆ L₀.1 := hinter ▸ Finset.subset_inter hLQ hLP
            exact hEq (M.eq_of_subset_of_rk_eq huL.1 hLL₀ (by omega))
          · rintro rfl; exact ⟨hP_pl, hLP⟩
        have hH_filt : (hypsAbove M L₀.1).filter (fun H => L ⊆ H) = hypsAbove M P := by
          ext H
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hH_L₀, hLH⟩
            obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hH_eq⟩ := u4_hyp_planes_eq_pair M hL₀ hH_L₀
            have hh := (mem_hypsAbove_iff M).mp hH_L₀
            have hp := (mem_planesAbove_iff M).mp hP_pl
            by_cases hPQ₁ : P = Q₁
            · refine (mem_hypsAbove_iff M).mpr ⟨hh.1, hh.2.1, ?_⟩
              rw [hPQ₁, hH_eq]; exact Finset.subset_union_left
            · by_cases hPQ₂ : P = Q₂
              · refine (mem_hypsAbove_iff M).mpr ⟨hh.1, hh.2.1, ?_⟩
                rw [hPQ₂, hH_eq]; exact Finset.subset_union_right
              · exfalso
                have hLL₀ : L ⊆ L₀.1 := by
                  intro x hxL
                  have hxP : x ∈ P := hLP hxL
                  have hxH : x ∈ Q₁ ∪ Q₂ := hH_eq ▸ hLH hxL
                  rcases Finset.mem_union.mp hxH with hx1 | hx2
                  · rw [← inter_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hP_pl hQ₁ hPQ₁]
                    exact Finset.mem_inter.mpr ⟨hxP, hx1⟩
                  · rw [← inter_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hP_pl hQ₂ hPQ₂]
                    exact Finset.mem_inter.mpr ⟨hxP, hx2⟩
                exact hEq (M.eq_of_subset_of_rk_eq huL.1 hLL₀ (by omega))
          · intro hHP
            have hh := (mem_hypsAbove_iff M).mp hHP
            have hp := (mem_planesAbove_iff M).mp hP_pl
            exact ⟨(mem_hypsAbove_iff M).mpr ⟨hh.1, hh.2.1, hp.2.2.trans hh.2.2⟩, hLP.trans hh.2.2⟩
        have hP3 := (mem_p3Set_iff M).mp (u4_plane_mem_p3Set M hL₀ hP_pl)
        rw [hH_filt, hP_filt, hP3.2.2, Finset.card_singleton]
        norm_num
      · push Not at hexP
        have hP_filt : (planesAbove M L₀.1).filter (fun Q => L ⊆ Q) = ∅ := by
          ext Q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact hexP Q
        -- Show L ∩ L₀ = ∅.
        have hdisj : ∀ x ∈ L, x ∉ L₀.1 := by
          intro x hxL hxL₀
          have hnot_sub : ¬ (L ⊆ L₀.1) := fun hsub =>
            hEq (M.eq_of_subset_of_rk_eq huL.1 hsub (by omega))
          obtain ⟨y, hyL, hyL₀⟩ := Finset.not_subset.mp hnot_sub
          let Py := M.cl (insert y L₀.1)
          have hPy_pl : Py ∈ planesAbove M L₀.1 := (mem_planesAbove_iff M).mpr
            ⟨M.isFlat_cl _, by rw [M.rk_cl_insert_eq_succ hu0.1 hyL₀, hu0.2.1],
             (Finset.subset_insert y L₀.1).trans (M.subset_cl _)⟩
          have hxy_ne : x ≠ y := fun h => hyL₀ (h ▸ hxL₀)
          have hcl_xy : M.cl ({x, y} : Finset α) = L := by
            have hsub : M.cl ({x, y} : Finset α) ⊆ L :=
              M.cl_subset_of_isFlat huL.1 (Finset.insert_subset hxL (Finset.singleton_subset_iff.mpr hyL))
            have hrk : M.rk (M.cl ({x, y} : Finset α)) = 2 := by
              rw [M.rk_cl, hS {x, y} (by rw [Finset.card_pair hxy_ne]), Finset.card_pair hxy_ne]
            exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub (by omega)
          have hLPy : L ⊆ Py := by
            rw [← hcl_xy]
            exact M.cl_subset_of_isFlat (M.isFlat_cl _)
              (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_of_mem hxL₀))
                (Finset.singleton_subset_iff.mpr (M.subset_cl _ (Finset.mem_insert_self y L₀.1))))
          exact hexP Py hPy_pl hLPy
        -- Pick two distinct points x, y ∈ L.
        have hLcard : 2 ≤ L.card := by have := M.rk_le_card L; omega
        obtain ⟨x, hxL, y, hyL, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
        have hxL₀ : x ∉ L₀.1 := hdisj x hxL
        have hyL₀ : y ∉ L₀.1 := hdisj y hyL
        have hcl_xy : M.cl ({x, y} : Finset α) = L := by
          have hsub : M.cl ({x, y} : Finset α) ⊆ L :=
            M.cl_subset_of_isFlat huL.1 (Finset.insert_subset hxL (Finset.singleton_subset_iff.mpr hyL))
          have hrk : M.rk (M.cl ({x, y} : Finset α)) = 2 := by
            rw [M.rk_cl, hS {x, y} (by rw [Finset.card_pair hxy]), Finset.card_pair hxy]
          exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub (by omega)
        let Px := M.cl (insert x L₀.1)
        let Py := M.cl (insert y L₀.1)
        have hPx_pl : Px ∈ planesAbove M L₀.1 := (mem_planesAbove_iff M).mpr
          ⟨M.isFlat_cl _, by rw [M.rk_cl_insert_eq_succ hu0.1 hxL₀, hu0.2.1],
           (Finset.subset_insert x L₀.1).trans (M.subset_cl _)⟩
        have hPy_pl : Py ∈ planesAbove M L₀.1 := (mem_planesAbove_iff M).mpr
          ⟨M.isFlat_cl _, by rw [M.rk_cl_insert_eq_succ hu0.1 hyL₀, hu0.2.1],
           (Finset.subset_insert y L₀.1).trans (M.subset_cl _)⟩
        have hne_xy : Px ≠ Py := by
          intro heq
          have hyPx : y ∈ Px := heq ▸ M.subset_cl _ (Finset.mem_insert_self y L₀.1)
          have hLPx : L ⊆ Px := by
            rw [← hcl_xy]
            exact M.cl_subset_of_isFlat (M.isFlat_cl _)
              (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x L₀.1))
                (Finset.singleton_subset_iff.mpr hyPx))
          exact hexP Px hPx_pl hLPx
        let H₀ := M.cl (Px ∪ Py)
        have hH₀_mem : H₀ ∈ hypsAbove M L₀.1 :=
          cl_union_mem_hypsAbove M hu0.1 hu0.2.1 hPx_pl hPy_pl hne_xy
        have hLH₀ : L ⊆ H₀ := by
          rw [← hcl_xy]
          exact M.cl_subset_of_isFlat (M.isFlat_cl _)
            (Finset.insert_subset
              (M.subset_cl _ (Finset.mem_union_left Py (M.subset_cl _ (Finset.mem_insert_self x L₀.1))))
              (Finset.singleton_subset_iff.mpr
                (M.subset_cl _ (Finset.mem_union_right Px (M.subset_cl _ (Finset.mem_insert_self y L₀.1))))))
        have hH_filt : (hypsAbove M L₀.1).filter (fun H => L ⊆ H) = {H₀} := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hH_L₀, hLH⟩
            obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hne12, _, hH_eq⟩ := u4_hyp_planes_eq_pair M hL₀ hH_L₀
            have hh := (mem_hypsAbove_iff M).mp hH_L₀
            have hxH : x ∈ Q₁ ∪ Q₂ := hH_eq ▸ hLH hxL
            have hyH : y ∈ Q₁ ∪ Q₂ := hH_eq ▸ hLH hyL
            have hPx_in : Px = Q₁ ∨ Px = Q₂ := by
              rcases Finset.mem_union.mp hxH with hx1 | hx2
              · exact Or.inl (cl_insert_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hQ₁ hx1 hxL₀)
              · exact Or.inr (cl_insert_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hQ₂ hx2 hxL₀)
            have hPy_in : Py = Q₁ ∨ Py = Q₂ := by
              rcases Finset.mem_union.mp hyH with hy1 | hy2
              · exact Or.inl (cl_insert_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hQ₁ hy1 hyL₀)
              · exact Or.inr (cl_insert_eq_of_mem_planesAbove M hu0.1 hu0.2.1 hQ₂ hy2 hyL₀)
            have hH_sub : Px ∪ Py ⊆ H := by
              rw [hH_eq]
              rcases hPx_in with rfl | rfl <;> rcases hPy_in with h | h
              · exact (hne_xy h.symm).elim
              · rw [h]
              · rw [h, Finset.union_comm]
              · exact (hne_xy h.symm).elim
            have hH₀H : H₀ ⊆ H := M.cl_subset_of_isFlat hh.1 hH_sub
            exact (M.eq_of_subset_of_rk_eq ((mem_hypsAbove_iff M).mp hH₀_mem).1 hH₀H
              (by rw [((mem_hypsAbove_iff M).mp hH₀_mem).2.1, hh.2.1])).symm
          · rintro rfl; exact ⟨hH₀_mem, hLH₀⟩
        rw [hH_filt, hP_filt, Finset.card_singleton, Finset.card_empty]
        norm_num
  -- Conclude -3 * w L₀.1 = 0, hence u L₀ = 0!
  rw [hswap] at hcomb
  have hsum_eq :
      ∑ L ∈ u4Set M,
        ((((hypsAbove M L₀.1).filter (fun H => L ⊆ H)).card : ℚ) -
          2 * (((planesAbove M L₀.1).filter (fun P => L ⊆ P)).card : ℚ)) * w L =
      -3 * w L₀.1 + ∑ L ∈ u4Set M, w L := by
    have hrewrite :
        ∑ L ∈ u4Set M,
          ((((hypsAbove M L₀.1).filter (fun H => L ⊆ H)).card : ℚ) -
            2 * (((planesAbove M L₀.1).filter (fun P => L ⊆ P)).card : ℚ)) * w L =
        ∑ L ∈ u4Set M, ((if L = L₀.1 then (-3 : ℚ) * w L₀.1 else 0) + w L) := by
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [hcoeff L hL]
      split_ifs with heq
      · subst heq; ring
      · ring
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq' (u4Set M) L₀.1]
    simp [hL₀]
  rw [hsum_eq, hglobal0, add_zero] at hcomb
  have hw0 : w L₀.1 = 0 := by linarith
  simpa [w, hL₀] using hw0

end Prop41

/-- **Proposition 4.1 (Rank-5 Line-Plane Incidence Bound):** For every simple rank-5 matroid `M`,
the number of lines `L` with `si(M / L) ≅ U_{3, 4}` (equivalently, `d₃(L) = 4` and `d₄(L) = 6`)
is at most the number of planes `P` contained in exactly `3` hyperplanes (`d₄(P) = 3`). -/
theorem rank5_u4_le_p3 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.IsSimple → M.rank = 5 →
      (M.flats.filter (fun L => M.rk L = 2 ∧
        (M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card = 4 ∧
        (M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card = 6)).card ≤
      (M.flats.filter (fun P => M.rk P = 3 ∧
        (M.flats.filter (fun H => M.rk H = 4 ∧ P ⊆ H)).card = 3)).card := by
  intro α _ _ M hS hr
  have hli := u4_incidence_linearIndependent M hS hr
  have hcard := (Pi.basisFun ℚ {P // P ∈ p3Set M}).card_le_card_of_linearIndependent hli
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

end ZmRank5RealRoots
