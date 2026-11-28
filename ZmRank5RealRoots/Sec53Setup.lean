module

public import ZmRank5RealRoots.Prop41Incidence
public import ZmRank5RealRoots.Rank3Pairs
public import ZmRank5RealRoots.Sec52TwoPlane

/-!
# Section 5.3: Contraction Transfer, Pair Partition Eq. (5), Lemma 5.1, and `4 * Margin ≤ Δ₅`

Establishes the complete global setup for connected, non-two-plane simple rank-5 matroids `M`:
1. **Contraction transfer at rank-2 lines `L`:** `W₁(si(M/L)) = d₃(L)`, `W₂(si(M/L)) = d₄(L)`,
   `p₁(si(M/L)) = |{{H₁, H₂} ⊆ L₄ : H₁ ∩ H₂ = L}|`, and `si(M/L) ≅ U_{3, 4} ↔ L ∈ 𝒰₄(M)`,
   lifting Lemma 4.1 (`rank3_p1_with_u34_slack`) directly to every line `L` of `M`.
2. **Exact pair partition Eq. (5):** `|E₂| + ∑_{P ∈ E_{≥3}} C(d₄(P), 2) + ∑_{L ∈ L₂} p₁(L) ≤ C(W₄, 2)`.
3. **Graph `G₂` and Lemma 5.1:** Handshake `2 |E₂| = ∑_H deg_{G₂}(H)`, injectivity of
   `H ↦ P_H` (`T₃^{≥4}`) and `H ↦ L_H` (`T₂`), skew-line property `rk(L_{H₁} ∪ L_{H₂}) = 4`,
   `|T₂| ≤ 3`, and pairwise disjointness of `𝒫(H)` (`H ∈ T₂`) and `𝒫_{T3}`.
4. **Exact integer assembly Eq. (6)–(7) (`four_margin_le_disc`):** Using Proposition 4.1
   (`rank5_u4_le_p3`) and Lemma 4.1, proves
   `5 + ∑_{deg ≤ 2} (3 - deg) + ∑_{H ∈ T₃^{≥4}} (d_H² - 2 d_H - 1) + ∑_{H ∈ T₂^{≥4}} 4 Δ(H) ≤ Δ₅(M)`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section Sec53Setup

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Common Intersection of a Pair of Sets and Rank-2 Contraction Transfer -/

/-- Common intersection of a finite collection of subsets of `α`. -/
def meet2 (e : Finset (Finset α)) : Finset α :=
  Finset.univ.filter (fun x : α => ∀ H ∈ e, x ∈ H)

lemma meet2_pair (H₁ H₂ : Finset α) :
    meet2 ({H₁, H₂} : Finset (Finset α)) = H₁ ∩ H₂ := by
  ext x; simp [meet2]

/-- Number of unordered pairs of hyperplanes of `M` whose intersection equals `L`. -/
noncomputable def lineHypPairs (M : FinMatroid α) (L : Finset α) : ℕ :=
  (((M.flats.filter (fun H => M.rk H = 4)).powersetCard 2).filter
    (fun e => meet2 e = L)).card

/-- Contraction transfer for any rank-2 flat `L` of a simple rank-5 matroid `M`:
points, lines, disjoint line pairs, and `U_{3, 4}` characterization of `N := si(M / L)`. -/
lemma contractFlat_line_stats (M : FinMatroid α) (_hS : M.IsSimple) (hr : M.rank = 5)
    {L : Finset α} (hL : M.IsFlat L) (hrL : M.rk L = 2) :
    let N := M.contractFlat hL
    N.IsSimple ∧
    N.rank = 3 ∧
    (N.flats.filter (fun P => N.rk P = 1)).card = (planesAbove M L).card ∧
    (N.flats.filter (fun H => N.rk H = 2)).card = (hypsAbove M L).card ∧
    N.disjointLinePairs = lineHypPairs M L ∧
    ((Fintype.card (M.CoverAtom L) = 4 ∧
      ∀ S : Finset (M.CoverAtom L), N.rk S = min 3 S.card) ↔ L ∈ u4Set M) := by
  intro N
  have hNS : N.IsSimple := M.contractFlat_isSimple hL
  have hNr : N.rank = 3 := by rw [M.contractFlat_rank hL, hr, hrL]
  have hslice1 : M.slice L Finset.univ 1 = planesAbove M L := by
    ext P; simp only [M.mem_slice_iff, planesAbove, Finset.mem_filter, M.mem_flats_iff,
      Finset.subset_univ, true_and, hrL]; tauto
  have hcard_atom : Fintype.card (M.CoverAtom L) = (planesAbove M L).card := by
    rw [Fintype.card_coe, hslice1]
  have hW1 : (N.flats.filter (fun P => N.rk P = 1)).card = (planesAbove M L).card := by
    rw [simple_rank1_flats N hNS, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ, hcard_atom]
  have hW2 : (N.flats.filter (fun H => N.rk H = 2)).card = (hypsAbove M L).card := by
    refine Finset.card_bij (fun S _ => M.liftCover L S) ?_ ?_ ?_
    · intro S hSmem
      have hs := Finset.mem_filter.mp hSmem
      have hSf : N.IsFlat S := (N.mem_flats_iff).mp hs.1
      have hrS : M.rk (M.liftCover L S) - 2 = 2 := by simpa [N, contractFlat_rk, hrL] using hs.2
      have hge : 2 ≤ M.rk (M.liftCover L S) := hrL ▸ M.rk_mono (M.subset_liftCover L S)
      exact (mem_hypsAbove_iff M).mpr
        ⟨M.isFlat_liftCover_of_isFlat hL hSf, by omega, M.subset_liftCover L S⟩
    · intro S₁ h1 S₂ h2 heq
      have h1f := (N.mem_flats_iff).mp (Finset.mem_filter.mp h1).1
      have h2f := (N.mem_flats_iff).mp (Finset.mem_filter.mp h2).1
      rw [← M.flatToCover_liftCover_of_isFlat hL h1f, ← M.flatToCover_liftCover_of_isFlat hL h2f, heq]
    · intro H hH
      have hh := (mem_hypsAbove_iff M).mp hH
      refine ⟨M.flatToCover L H, ?_, M.liftCover_flatToCover hL hh.1 hh.2.2⟩
      refine Finset.mem_filter.mpr ⟨(N.mem_flats_iff).mpr (M.isFlat_flatToCover_of_isFlat hL hh.1 hh.2.2), ?_⟩
      simp [N, contractFlat_rk, M.liftCover_flatToCover hL hh.1 hh.2.2, hh.2.1, hrL]
  have hp1 : N.disjointLinePairs = lineHypPairs M L := by
    rw [N.disjointLinePairs_eq_filter]
    unfold lineHypPairs
    let LN := N.flats.filter (fun S => N.rk S = 2)
    let H4 := M.flats.filter (fun H => M.rk H = 4)
    have hlift_H4 : ∀ S ∈ LN, M.liftCover L S ∈ H4 := by
      intro S hSm
      have hs := Finset.mem_filter.mp hSm
      have hSf := (N.mem_flats_iff).mp hs.1
      have hrS : M.rk (M.liftCover L S) - 2 = 2 := by simpa [N, contractFlat_rk, hrL] using hs.2
      have hge : 2 ≤ M.rk (M.liftCover L S) := hrL ▸ M.rk_mono (M.subset_liftCover L S)
      exact Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr (M.isFlat_liftCover_of_isFlat hL hSf), by omega⟩
    refine Finset.card_bij (fun e _ => e.image (M.liftCover L)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨S₁, S₂, hne, rfl⟩ := Finset.card_eq_two.mp he.1.2
      have hS1 := he.1.1 (Finset.mem_insert_self _ _)
      have hS2 := he.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hd := he.2 S₁ (Finset.mem_insert_self _ _) S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
      have hS1f := (N.mem_flats_iff).mp (Finset.mem_filter.mp hS1).1
      have hS2f := (N.mem_flats_iff).mp (Finset.mem_filter.mp hS2).1
      have hne_lift : M.liftCover L S₁ ≠ M.liftCover L S₂ := fun heq => hne (by
        rw [← M.flatToCover_liftCover_of_isFlat hL hS1f, ← M.flatToCover_liftCover_of_isFlat hL hS2f, heq])
      rw [Finset.image_insert, Finset.image_singleton]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne_lift⟩, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH
        · exact hlift_H4 S₁ hS1
        · rw [Finset.mem_singleton.mp hH]; exact hlift_H4 S₂ hS2
      · rw [meet2_pair, ← M.liftCover_inter hL, Finset.disjoint_iff_inter_eq_empty.mp hd, M.liftCover_empty]
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at he₁ he₂
      ext S
      constructor
      · intro hS1
        have himg : M.liftCover L S ∈ e₂.image (M.liftCover L) := heq ▸ Finset.mem_image.mpr ⟨S, hS1, rfl⟩
        rcases Finset.mem_image.mp himg with ⟨T, hT2, hTeq⟩
        have hSf := (N.mem_flats_iff).mp (Finset.mem_filter.mp (he₁.1.1 hS1)).1
        have hTf := (N.mem_flats_iff).mp (Finset.mem_filter.mp (he₂.1.1 hT2)).1
        have hST : T = S := by
          rw [← M.flatToCover_liftCover_of_isFlat hL hTf, ← M.flatToCover_liftCover_of_isFlat hL hSf, hTeq]
        exact hST ▸ hT2
      · intro hS2
        have himg : M.liftCover L S ∈ e₁.image (M.liftCover L) := heq.symm ▸ Finset.mem_image.mpr ⟨S, hS2, rfl⟩
        rcases Finset.mem_image.mp himg with ⟨T, hT1, hTeq⟩
        have hSf := (N.mem_flats_iff).mp (Finset.mem_filter.mp (he₂.1.1 hS2)).1
        have hTf := (N.mem_flats_iff).mp (Finset.mem_filter.mp (he₁.1.1 hT1)).1
        have hST : T = S := by
          rw [← M.flatToCover_liftCover_of_isFlat hL hTf, ← M.flatToCover_liftCover_of_isFlat hL hSf, hTeq]
        exact hST ▸ hT1
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp he.1.2
      have hH1 := Finset.mem_filter.mp (he.1.1 (Finset.mem_insert_self _ _))
      have hH2 := Finset.mem_filter.mp (he.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hinter : H₁ ∩ H₂ = L := by have he2 := he.2; rwa [meet2_pair] at he2
      have hL1 : L ⊆ H₁ := by rw [← hinter]; exact Finset.inter_subset_left
      have hL2 : L ⊆ H₂ := by rw [← hinter]; exact Finset.inter_subset_right
      let S₁ := M.flatToCover L H₁
      let S₂ := M.flatToCover L H₂
      have hlift1 : M.liftCover L S₁ = H₁ := M.liftCover_flatToCover hL ((M.mem_flats_iff).mp hH1.1) hL1
      have hlift2 : M.liftCover L S₂ = H₂ := M.liftCover_flatToCover hL ((M.mem_flats_iff).mp hH2.1) hL2
      have hS1_LN : S₁ ∈ LN := Finset.mem_filter.mpr
        ⟨(N.mem_flats_iff).mpr (M.isFlat_flatToCover_of_isFlat hL ((M.mem_flats_iff).mp hH1.1) hL1),
         by simp [N, contractFlat_rk, hlift1, hH1.2, hrL]⟩
      have hS2_LN : S₂ ∈ LN := Finset.mem_filter.mpr
        ⟨(N.mem_flats_iff).mpr (M.isFlat_flatToCover_of_isFlat hL ((M.mem_flats_iff).mp hH2.1) hL2),
         by simp [N, contractFlat_rk, hlift2, hH2.2, hrL]⟩
      have hneS : S₁ ≠ S₂ := fun h => hne (by rw [← hlift1, ← hlift2, h])
      have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun P hP1 hP2 => by
        have h1 : P.1 ⊆ H₁ := (Finset.mem_filter.mp hP1).2
        have h2 : P.1 ⊆ H₂ := (Finset.mem_filter.mp hP2).2
        have hsub : P.1 ⊆ L := (Finset.subset_inter h1 h2).trans hinter.le
        have hPrk := ((M.mem_slice_iff).mp P.2).2.2.2
        have := M.rk_mono hsub; omega
      refine ⟨{S₁, S₂}, ?_, by rw [Finset.image_insert, Finset.image_singleton, hlift1, hlift2]⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair hneS⟩, ?_⟩
      · intro S hSm; rcases Finset.mem_insert.mp hSm with rfl | hSm
        · exact hS1_LN
        · rwa [Finset.mem_singleton.mp hSm]
      · intro A hA B hB hAB
        rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
        · exact (hAB rfl).elim
        · rw [Finset.mem_singleton.mp hB]; exact hdisjS
        · rw [Finset.mem_singleton.mp hA]; exact hdisjS.symm
        · rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB] at hAB; exact (hAB rfl).elim
  have hu34 : (Fintype.card (M.CoverAtom L) = 4 ∧
      ∀ S : Finset (M.CoverAtom L), N.rk S = min 3 S.card) ↔ L ∈ u4Set M := by
    rw [mem_u4Set_iff M, hcard_atom, ← hW2]
    constructor
    · rintro ⟨hc4, hrk_min⟩
      refine ⟨hL, hrL, hc4, ?_⟩
      have heq : N.flats.filter (fun H => N.rk H = 2) = Finset.univ.powersetCard 2 := by
        ext S
        simp only [Finset.mem_filter, N.mem_flats_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hSf, hrS⟩
          rw [hrk_min S] at hrS
          by_contra hne2
          have hge3 : 3 ≤ S.card := by omega
          omega
        · intro hc2
          refine ⟨fun x hx => ?_, by rw [hrk_min S, hc2]; norm_num⟩
          rw [hrk_min S, hrk_min (insert x S), Finset.card_insert_of_notMem hx, hc2]; decide
      rw [heq, Finset.card_powersetCard, Finset.card_univ, hcard_atom, hc4]; decide
    · rintro ⟨_, _, hc4, hW2_6⟩
      refine ⟨hc4, fun S => ?_⟩
      have hle4 : S.card ≤ 4 := by
        have := Finset.card_le_univ S; rw [hcard_atom, hc4] at this; exact this
      by_cases hc2 : S.card ≤ 2
      · rw [hNS S hc2]; omega
      · by_cases hc4' : S.card = 4
        · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hcard_atom, hc4, hc4'])
          rw [hc4', hSu]; change N.rank = min 3 4; rw [hNr]; norm_num
        · have hc3 : S.card = 3 := by omega
          have hle3 : N.rk S ≤ 3 := hNr ▸ N.rk_mono (Finset.subset_univ S)
          have hge2 : 2 ≤ N.rk S := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            have := N.rk_mono (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
            rwa [simple_rk_pair N hNS hab] at this
          by_contra hne3
          have hrS2 : N.rk S = 2 := by omega
          -- If `S` is a 3-point rank-2 set in a 4-point simple rank-3 matroid, `N` has only 4 lines!
          have hSflat : N.IsFlat S := by
            intro q hq
            have hSu : insert q S = Finset.univ := Finset.eq_univ_of_card _
              (by rw [Finset.card_insert_of_notMem hq, hc3, hcard_atom, hc4])
            rw [hSu]; change N.rk S < N.rank; omega
          have hcomp : Sᶜ.card = 1 := by rw [Finset.card_compl, hcard_atom, hc4, hc3]
          obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcomp
          have hqnotS : q ∉ S := by
            have : q ∈ Sᶜ := hq_eq ▸ Finset.mem_singleton_self q
            exact Finset.mem_compl.mp this
          have hlines_sub : N.flats.filter (fun K => N.rk K = 2) ⊆
              insert S (S.image (fun p => ({p, q} : Finset (M.CoverAtom L)))) := by
            intro K hK
            have hk := Finset.mem_filter.mp hK
            have hKf := (N.mem_flats_iff).mp hk.1
            by_cases hqK : q ∈ K
            · have hKinter : (K ∩ S).card ≤ 1 := by
                by_contra hgt
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (K ∩ S).card)
                have hsub : ({a, b} : Finset _) ⊆ K ∩ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
                have h2 : 2 ≤ N.rk (K ∩ S) := by
                  have := N.rk_mono hsub; rwa [simple_rk_pair N hNS hab] at this
                have hleK : N.rk (K ∩ S) ≤ 2 := hk.2 ▸ N.rk_mono Finset.inter_subset_left
                have heqS : K ∩ S = S := N.eq_of_subset_of_rk_eq (N.isFlat_inter hKf hSflat)
                  Finset.inter_subset_right (by omega)
                have heqK : K ∩ S = K := N.eq_of_subset_of_rk_eq (N.isFlat_inter hKf hSflat)
                  Finset.inter_subset_left (by omega)
                exact hqnotS (heqS ▸ heqK.symm ▸ hqK)
              have hKge2 : 2 ≤ K.card := by have := N.rk_le_card K; omega
              have hKsub : K ⊆ insert q S := fun z _ => by
                by_cases hzS : z ∈ S
                · exact Finset.mem_insert_of_mem hzS
                · have : z ∈ Sᶜ := Finset.mem_compl.mpr hzS
                  rw [hq_eq, Finset.mem_singleton] at this; exact this ▸ Finset.mem_insert_self q S
              have hKSne : (K ∩ S).Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                have hKq : K ⊆ {q} := fun z hz => by
                  rcases Finset.mem_insert.mp (hKsub hz) with rfl | hzS
                  · exact Finset.mem_singleton_self z
                  · exact (Finset.notMem_empty z (hemp ▸ Finset.mem_inter.mpr ⟨hz, hzS⟩)).elim
                have := Finset.card_le_card hKq; simp at this; omega
              obtain ⟨p, hp⟩ := hKSne
              have hpK := (Finset.mem_inter.mp hp).1
              have hpS := (Finset.mem_inter.mp hp).2
              have hKeq : K = {p, q} := by
                apply Finset.Subset.antisymm
                · intro z hz
                  rcases Finset.mem_insert.mp (hKsub hz) with rfl | hzS
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  · have hzKS : z ∈ K ∩ S := Finset.mem_inter.mpr ⟨hz, hzS⟩
                    have hsing : K ∩ S = {p} := Finset.eq_singleton_iff_unique_mem.mpr
                      ⟨hp, fun w hw => by
                        by_contra hne
                        have hsub2 : ({w, p} : Finset _) ⊆ K ∩ S :=
                          Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hp)
                        have := Finset.card_le_card hsub2; rw [Finset.card_pair hne] at this; omega⟩
                    rw [hsing, Finset.mem_singleton] at hzKS
                    exact hzKS ▸ Finset.mem_insert_self p {q}
                · exact Finset.insert_subset hpK (Finset.singleton_subset_iff.mpr hqK)
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hpS, hKeq.symm⟩)
            · have hKS : K ⊆ S := fun z hz => by
                by_contra hzS
                have : z ∈ Sᶜ := Finset.mem_compl.mpr hzS
                rw [hq_eq, Finset.mem_singleton] at this; exact hqK (this ▸ hz)
              have hKS_eq : K = S := N.eq_of_subset_of_rk_eq hKf hKS (by omega)
              rw [hKS_eq]; exact Finset.mem_insert_self S _
          have hcard_le : (N.flats.filter (fun K => N.rk K = 2)).card ≤ 4 := by
            calc (N.flats.filter (fun K => N.rk K = 2)).card
                  ≤ (insert S (S.image (fun p => ({p, q} : Finset (M.CoverAtom L))))).card :=
                    Finset.card_le_card hlines_sub
                _ ≤ (S.image (fun p => ({p, q} : Finset (M.CoverAtom L)))).card + 1 :=
                    Finset.card_insert_le S _
                _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
                _ = 4 := by omega
          omega
  exact ⟨hNS, hNr, hW1, hW2, hp1, hu34⟩

/-- **Lifted Lemma 4.1 for every rank-2 line `L` of a simple rank-5 matroid `M`:**
`2 * (d₄(L) - d₃(L)) ≤ p₁(L) + (if L ∈ 𝒰₄(M) then 1 else 0)`. -/
lemma rank5_line_p1_bound (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {L : Finset α} (hL : M.IsFlat L) (hrL : M.rk L = 2) :
    2 * ((hypsAbove M L).card : ℤ) - 2 * ((planesAbove M L).card : ℤ) ≤
      (lineHypPairs M L : ℤ) + if L ∈ u4Set M then 1 else 0 := by
  obtain ⟨hNS, hNr, hW1, hW2, hp1, hu34⟩ := contractFlat_line_stats M hS hr hL hrL
  have h := (M.contractFlat hL).rank3_p1_with_u34_slack hNS hNr
  rw [hW1, hW2, hp1] at h
  have hite : (if Fintype.card (M.CoverAtom L) = 4 ∧
      ∀ S : Finset (M.CoverAtom L), (M.contractFlat hL).rk S = min 3 S.card
      then (1 : ℤ) else 0) = (if L ∈ u4Set M then 1 else 0) := by
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 (hu34.mp h1)).elim
    · exact (h1 (hu34.mpr h3)).elim
    · rfl
  rwa [hite] at h

/-! ### 2. Pair Partition Eq. (5) and Graph `G₂` Handshake -/

/-- **Eq. (5) Hyperplane-Pair Partition:** For every simple rank-5 matroid `M`,
`|E₂| + ∑_{P ∈ E_{≥3}} C(d₄(P), 2) + ∑_{L ∈ L₂} p₁(L) ≤ C(W₄, 2)`. -/
lemma rank5_hyperplane_pair_partition (M : FinMatroid α) (_hS : M.IsSimple) (hr : M.rank = 5) :
    let H4 := M.flats.filter (fun H => M.rk H = 4)
    let P3 := M.flats.filter (fun P => M.rk P = 3)
    let L2 := M.flats.filter (fun L => M.rk L = 2)
    let d4 := fun P : Finset α => (hypsAbove M P).card
    let E2 := P3.filter (fun P => d4 P = 2)
    let Ege3 := P3.filter (fun P => 3 ≤ d4 P)
    E2.card + (∑ P ∈ Ege3, Nat.choose (d4 P) 2) + (∑ L ∈ L2, lineHypPairs M L) ≤
      Nat.choose H4.card 2 := by
  intro H4 P3 L2 d4 E2 Ege3
  let QP (P : Finset α) := (H4.powersetCard 2).filter (fun e => meet2 e = P)
  let QL (L : Finset α) := (H4.powersetCard 2).filter (fun e => meet2 e = L)
  have hQP_card : ∀ P ∈ P3, (QP P).card = Nat.choose (d4 P) 2 := by
    intro P hP
    have hp := Finset.mem_filter.mp hP
    have hPf := (M.mem_flats_iff).mp hp.1
    have heq : QP P = (hypsAbove M P).powersetCard 2 := by
      ext e
      simp only [QP, Finset.mem_filter, Finset.mem_powersetCard, hypsAbove, H4]
      constructor
      · rintro ⟨⟨heH, hc2⟩, hmeet⟩
        refine ⟨fun H hH => ?_, hc2⟩
        have hh := Finset.mem_filter.mp (heH hH)
        refine Finset.mem_filter.mpr ⟨hh.1, hh.2, fun x hxP => ?_⟩
        have hxM : x ∈ meet2 e := hmeet.symm ▸ hxP
        simp only [meet2, Finset.mem_filter] at hxM
        exact hxM.2 H hH
      · rintro ⟨heSub, hc2⟩
        obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
        have h1 := Finset.mem_filter.mp (heSub (Finset.mem_insert_self _ _))
        have h2 := Finset.mem_filter.mp (heSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        refine ⟨⟨fun H hH => ?_, Finset.card_pair hne⟩, ?_⟩
        · have hh := Finset.mem_filter.mp (heSub hH); exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1⟩
        · rw [meet2_pair]
          have hPsub : P ⊆ H₁ ∩ H₂ := Finset.subset_inter h1.2.2 h2.2.2
          have hH1f := (M.mem_flats_iff).mp h1.1
          have hH2f := (M.mem_flats_iff).mp h2.1
          have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq hH1f
            (h ▸ Finset.inter_subset_right) (by omega))
          have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH1f hH2f)
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
          have hge := M.rk_mono hPsub
          exact (M.eq_of_subset_of_rk_eq hPf hPsub (by omega)).symm
    rw [heq, Finset.card_powersetCard]
  have hd4_ge2 : ∀ P ∈ P3, 2 ≤ d4 P := by
    intro P hP
    have hp := Finset.mem_filter.mp hP
    have heq : hypsAbove M P = M.slice P Finset.univ 1 := by
      ext H; simp only [hypsAbove, M.mem_slice_iff, Finset.mem_filter, M.mem_flats_iff,
        Finset.subset_univ, true_and, hp.2]; tauto
    show 2 ≤ (hypsAbove M P).card
    rw [heq]
    exact M.card_slice_one_ge_two ((M.mem_flats_iff).mp hp.1) M.isFlat_univ (Finset.subset_univ P)
      (by change 2 ≤ M.rank - M.rk P; omega)
  have hP3_part : E2 ∪ Ege3 = P3 := by
    ext P; simp only [E2, Ege3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have h2 := hd4_ge2 P h
      by_cases he : d4 P = 2
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, by omega⟩
  have hE_disj : Disjoint E2 Ege3 := Finset.disjoint_left.mpr fun P h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hQP_disj : Set.PairwiseDisjoint (P3 : Set (Finset α)) QP := fun P₁ _ P₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hQL_disj : Set.PairwiseDisjoint (L2 : Set (Finset α)) QL := fun L₁ _ L₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hPL_disj : Disjoint (P3.biUnion QP) (L2.biUnion QL) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases Finset.mem_biUnion.mp h1 with ⟨P, hP, h1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨L, hL, h2⟩
      have heq : P = L := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have h3 := (Finset.mem_filter.mp hP).2
      have h2' := (Finset.mem_filter.mp hL).2
      rw [heq] at h3; omega
  have hsub : P3.biUnion QP ∪ L2.biUnion QL ⊆ H4.powersetCard 2 :=
    Finset.union_subset (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_union_of_disjoint hPL_disj,
    Finset.card_biUnion hQP_disj, Finset.card_biUnion hQL_disj,
    ← hP3_part, Finset.sum_union hE_disj] at hc
  have hE2_sum : ∑ P ∈ E2, (QP P).card = E2.card := by
    calc ∑ P ∈ E2, (QP P).card = ∑ _P ∈ E2, 1 := Finset.sum_congr rfl fun P hP => by
          rw [hQP_card P (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2]; decide
      _ = E2.card := by simp
  have hEge3_sum : ∑ P ∈ Ege3, (QP P).card = ∑ P ∈ Ege3, Nat.choose (d4 P) 2 :=
    Finset.sum_congr rfl fun P hP => hQP_card P (Finset.mem_filter.mp hP).1
  rw [hE2_sum, hEge3_sum] at hc
  exact hc

/-- Exact pair partition inside `hypsAbove M L` for any rank-2 flat `L` of a simple rank-5 matroid:
`C(d₄(L), 2) = p₁(L) + e₂(L) + ∑_{P ∈ P(L) ∩ E_{≥3}} C(d₄(P), 2)`. -/
lemma rank5_line_local_pair_partition (M : FinMatroid α) (_hS : M.IsSimple) (hr : M.rank = 5)
    {L : Finset α} (hL : M.IsFlat L) (hrL : M.rk L = 2) :
    let d4 := fun P : Finset α => (hypsAbove M P).card
    let PL := planesAbove M L
    let e2L := (PL.filter (fun P => d4 P = 2)).card
    let Pge3 := PL.filter (fun P => 3 ≤ d4 P)
    Nat.choose (hypsAbove M L).card 2 =
      lineHypPairs M L + e2L + ∑ P ∈ Pge3, Nat.choose (d4 P) 2 := by
  intro d4 PL e2L Pge3
  let HL := hypsAbove M L
  let Q0 := (HL.powersetCard 2).filter (fun e => meet2 e = L)
  let QP (P : Finset α) := (HL.powersetCard 2).filter (fun e => meet2 e = P)
  have hQ0_eq : Q0.card = lineHypPairs M L := by
    unfold lineHypPairs
    congr 1; ext e
    simp only [Q0, HL, hypsAbove, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨he, hc2⟩, hmeet⟩
      refine ⟨⟨fun H hH => ?_, hc2⟩, hmeet⟩
      have hh := Finset.mem_filter.mp (he hH); exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1⟩
    · rintro ⟨⟨he, hc2⟩, hmeet⟩
      refine ⟨⟨fun H hH => ?_, hc2⟩, hmeet⟩
      have hh := Finset.mem_filter.mp (he hH)
      refine Finset.mem_filter.mpr ⟨hh.1, hh.2, fun x hxL => ?_⟩
      have hxM : x ∈ meet2 e := hmeet.symm ▸ hxL
      simp only [meet2, Finset.mem_filter] at hxM
      exact hxM.2 H hH
  have hQP_card : ∀ P ∈ PL, (QP P).card = Nat.choose (d4 P) 2 := by
    intro P hP
    have hp := (mem_planesAbove_iff M).mp hP
    have heq : QP P = (hypsAbove M P).powersetCard 2 := by
      ext e
      simp only [QP, HL, Finset.mem_filter, Finset.mem_powersetCard, hypsAbove]
      constructor
      · rintro ⟨⟨he, hc2⟩, hmeet⟩
        refine ⟨fun H hH => ?_, hc2⟩
        have hh := Finset.mem_filter.mp (he hH)
        refine Finset.mem_filter.mpr ⟨hh.1, hh.2.1, fun x hxP => ?_⟩
        have hxM : x ∈ meet2 e := hmeet.symm ▸ hxP
        simp only [meet2, Finset.mem_filter] at hxM
        exact hxM.2 H hH
      · rintro ⟨he, hc2⟩
        obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
        have h1 := Finset.mem_filter.mp (he (Finset.mem_insert_self _ _))
        have h2 := Finset.mem_filter.mp (he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        refine ⟨⟨fun H hH => ?_, Finset.card_pair hne⟩, ?_⟩
        · have hh := Finset.mem_filter.mp (he hH)
          exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1, hp.2.2.trans hh.2.2⟩
        · rw [meet2_pair]
          have hPsub : P ⊆ H₁ ∩ H₂ := Finset.subset_inter h1.2.2 h2.2.2
          have hH1f := (M.mem_flats_iff).mp h1.1
          have hH2f := (M.mem_flats_iff).mp h2.1
          have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq hH1f
            (h ▸ Finset.inter_subset_right) (by omega))
          have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH1f hH2f)
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
          have hge := M.rk_mono hPsub
          exact (M.eq_of_subset_of_rk_eq hp.1 hPsub (by omega)).symm
    rw [heq, Finset.card_powersetCard]
  have hd4_ge2 : ∀ P ∈ PL, 2 ≤ d4 P := by
    intro P hP
    have hp := (mem_planesAbove_iff M).mp hP
    have heq : hypsAbove M P = M.slice P Finset.univ 1 := by
      ext H; simp only [hypsAbove, M.mem_slice_iff, Finset.mem_filter, M.mem_flats_iff,
        Finset.subset_univ, true_and, hp.2.1]; tauto
    show 2 ≤ (hypsAbove M P).card
    rw [heq]
    exact M.card_slice_one_ge_two hp.1 M.isFlat_univ (Finset.subset_univ P)
      (by change 2 ≤ M.rank - M.rk P; omega)
  have hcover : HL.powersetCard 2 = Q0 ∪ PL.biUnion QP := by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Q0, QP, Finset.mem_filter]
    constructor
    · intro he
      obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
      have h1 := (mem_hypsAbove_iff M).mp ((Finset.mem_powersetCard.mp he).1 (Finset.mem_insert_self _ _))
      have h2 := (mem_hypsAbove_iff M).mp ((Finset.mem_powersetCard.mp he).1
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hLsub : L ⊆ H₁ ∩ H₂ := Finset.subset_inter h1.2.2 h2.2.2
      have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq h1.1
        (h ▸ Finset.inter_subset_right) (by omega))
      have hlt := M.rk_lt_of_ssubset (M.isFlat_inter h1.1 h2.1)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
      have hge := M.rk_mono hLsub
      have hcases : M.rk (H₁ ∩ H₂) = 2 ∨ M.rk (H₁ ∩ H₂) = 3 := by omega
      rcases hcases with hr2 | hr3
      · left; exact ⟨he, by rw [meet2_pair]; exact (M.eq_of_subset_of_rk_eq hL hLsub (by omega)).symm⟩
      · right
        exact ⟨H₁ ∩ H₂, (mem_planesAbove_iff M).mpr ⟨M.isFlat_inter h1.1 h2.1, hr3, hLsub⟩,
          he, meet2_pair H₁ H₂⟩
    · rintro (⟨he, _⟩ | ⟨P, _, he, _⟩) <;> exact he
  have hdisj0 : Disjoint Q0 (PL.biUnion QP) := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_biUnion.mp h2 with ⟨P, hP, h2⟩
    have heq : L = P := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    have h3 := ((mem_planesAbove_iff M).mp hP).2.1
    rw [← heq] at h3; omega
  have hQP_disj : Set.PairwiseDisjoint (PL : Set (Finset α)) QP := fun P₁ _ P₂ _ hne =>
    Finset.disjoint_left.mpr fun e h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hPL_part : PL.filter (fun P => d4 P = 2) ∪ Pge3 = PL := by
    ext P; simp only [Pge3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have h2 := hd4_ge2 P h
      by_cases he : d4 P = 2
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, by omega⟩
  have hE_disj : Disjoint (PL.filter (fun P => d4 P = 2)) Pge3 :=
    Finset.disjoint_left.mpr fun P h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard := congrArg Finset.card hcover
  rw [Finset.card_powersetCard, Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hQP_disj,
    ← hPL_part, Finset.sum_union hE_disj, hQ0_eq] at hcard
  have he2_sum : ∑ P ∈ PL.filter (fun P => d4 P = 2), (QP P).card = e2L := by
    calc ∑ P ∈ PL.filter (fun P => d4 P = 2), (QP P).card
          = ∑ _P ∈ PL.filter (fun P => d4 P = 2), 1 := Finset.sum_congr rfl fun P hP => by
            rw [hQP_card P (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2]; decide
        _ = e2L := by simp [e2L]
  have hge3_sum : ∑ P ∈ Pge3, (QP P).card = ∑ P ∈ Pge3, Nat.choose (d4 P) 2 :=
    Finset.sum_congr rfl fun P hP => hQP_card P (Finset.mem_filter.mp hP).1
  rw [he2_sum, hge3_sum] at hcard
  dsimp only [HL] at hcard
  omega

/-! ### 3. Graph `G₂`, Adjacency Complement Inclusion, and Lemma 5.1 -/

/-- `E₂(M)`: planes `P` of a rank-5 matroid contained in exactly `2` hyperplanes. -/
noncomputable def e2Planes (M : FinMatroid α) : Finset (Finset α) :=
  (M.flats.filter (fun P => M.rk P = 3)).filter (fun P => (hypsAbove M P).card = 2)

/-- `G₂`-neighborhood of a hyperplane `H`: hyperplanes `K ≠ H` with `H ∩ K ∈ E₂(M)`. -/
noncomputable def g2Nbhd (M : FinMatroid α) (H : Finset α) : Finset (Finset α) :=
  (M.flats.filter (fun K => M.rk K = 4)).filter (fun K => K ≠ H ∧ H ∩ K ∈ e2Planes M)

/-- `G₂`-degree of a hyperplane `H`. -/
noncomputable def g2Deg (M : FinMatroid α) (H : Finset α) : ℕ :=
  (g2Nbhd M H).card

/-- `𝒯₂(M)`: hyperplanes `H` with `rk(Hᶜ) = 2`. -/
noncomputable def t2Set (M : FinMatroid α) : Finset (Finset α) :=
  (M.flats.filter (fun H => M.rk H = 4)).filter (fun H => M.rk Hᶜ = 2)

/-- `𝒯₂^{≥4}(M)`: hyperplanes in `𝒯₂(M)` of `G₂`-degree `≥ 4`. -/
noncomputable def t2Ge4Set (M : FinMatroid α) : Finset (Finset α) :=
  (t2Set M).filter (fun H => 4 ≤ g2Deg M H)

/-- `𝒯₃^{≥4}(M)`: hyperplanes `H` with `rk(Hᶜ) = 3` and `G₂`-degree `≥ 4`. -/
noncomputable def t3Ge4Set (M : FinMatroid α) : Finset (Finset α) :=
  (M.flats.filter (fun H => M.rk H = 4)).filter (fun H => M.rk Hᶜ = 3 ∧ 4 ≤ g2Deg M H)

/-- If plane `P ∈ E₂(M)` is contained in distinct hyperplanes `H₁, H₂`, then `H₁ ∪ H₂ = univ`. -/
lemma union_eq_univ_of_d4_eq_two (M : FinMatroid α)
    {P H₁ H₂ : Finset α} (hP : M.IsFlat P) (hrP : M.rk P = 3)
    (hH₁ : M.IsFlat H₁) (hH₂ : M.IsFlat H₂) (hr1 : M.rk H₁ = 4) (hr2 : M.rk H₂ = 4)
    (hPH1 : P ⊆ H₁) (hPH2 : P ⊆ H₂) (hne : H₁ ≠ H₂)
    (hd2 : (hypsAbove M P).card = 2) :
    H₁ ∪ H₂ = Finset.univ := by
  have hm1 : H₁ ∈ hypsAbove M P := (mem_hypsAbove_iff M).mpr ⟨hH₁, hr1, hPH1⟩
  have hm2 : H₂ ∈ hypsAbove M P := (mem_hypsAbove_iff M).mpr ⟨hH₂, hr2, hPH2⟩
  have hset : hypsAbove M P = {H₁, H₂} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hm1 (Finset.singleton_subset_iff.mpr hm2))
      (by rw [hd2, Finset.card_pair hne])).symm
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hxP : x ∈ P
  · exact Or.inl (hPH1 hxP)
  · let H := M.cl (insert x P)
    have hHmem : H ∈ hypsAbove M P := (mem_hypsAbove_iff M).mpr
      ⟨M.isFlat_cl _, by rw [rk_cl_insert_eq_succ M hP hxP, hrP],
       (Finset.subset_insert x P).trans (M.subset_cl _)⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hHmem
    have hxH : x ∈ H := M.subset_cl _ (Finset.mem_insert_self x P)
    rcases hHmem with rfl | rfl
    · exact Or.inl hxH
    · exact Or.inr hxH

lemma g2_adj_compl_subset (M : FinMatroid α)
    {H K : Finset α} (hH : H ∈ M.flats.filter (fun H => M.rk H = 4))
    (hK : K ∈ g2Nbhd M H) :
    Hᶜ ⊆ K ∧ M.cl Hᶜ ⊆ K := by
  have hh := Finset.mem_filter.mp hH
  have hk := Finset.mem_filter.mp hK
  have hk4 := Finset.mem_filter.mp hk.1
  have hP := Finset.mem_filter.mp hk.2.2
  have hP3 := Finset.mem_filter.mp hP.1
  have hu := union_eq_univ_of_d4_eq_two M ((M.mem_flats_iff).mp hP3.1) hP3.2
    ((M.mem_flats_iff).mp hh.1) ((M.mem_flats_iff).mp hk4.1) hh.2 hk4.2
    Finset.inter_subset_left Finset.inter_subset_right hk.2.1.symm hP.2
  have hsub : Hᶜ ⊆ K := fun x hx => by
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h | h
    · exact ((Finset.mem_compl.mp hx) h).elim
    · exact h
  exact ⟨hsub, M.cl_subset_of_isFlat ((M.mem_flats_iff).mp hk4.1) hsub⟩

lemma rank5_g2_handshake (M : FinMatroid α) :
    ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), g2Deg M H = 2 * (e2Planes M).card := by
  let H4 := M.flats.filter (fun H => M.rk H = 4)
  let ord := (H4 ×ˢ H4).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∩ p.2 ∈ e2Planes M)
  have hLHS : ord.card = ∑ H ∈ H4, g2Deg M H := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold g2Deg g2Nbhd
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases h : H ≠ K ∧ H ∩ K ∈ e2Planes M
    · simp [h, h.1.symm]
    · have h' : ¬ (K ≠ H ∧ H ∩ K ∈ e2Planes M) := fun ⟨a, b⟩ => h ⟨a.symm, b⟩
      simp [h, h']
  have hRHS : ord.card = 2 * (e2Planes M).card := by
    have hbi : ord = (e2Planes M).biUnion (fun P =>
        ((hypsAbove M P) ×ˢ (hypsAbove M P)).filter (fun q => q.1 ≠ q.2)) := by
      ext ⟨H₁, H₂⟩
      simp only [ord, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, hypsAbove, H4]
      constructor
      · rintro ⟨⟨⟨h1f, hr1⟩, ⟨h2f, hr2⟩⟩, hne, hPE2⟩
        exact ⟨H₁ ∩ H₂, hPE2, ⟨⟨h1f, hr1, Finset.inter_subset_left⟩,
          ⟨h2f, hr2, Finset.inter_subset_right⟩⟩, hne⟩
      · rintro ⟨P, hPE2, ⟨⟨h1f, hr1, hP1⟩, ⟨h2f, hr2, hP2⟩⟩, hne⟩
        have hP3 := Finset.mem_filter.mp (Finset.mem_filter.mp hPE2).1
        have hPsub : P ⊆ H₁ ∩ H₂ := Finset.subset_inter hP1 hP2
        have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq ((M.mem_flats_iff).mp h1f)
          (h ▸ Finset.inter_subset_right) (by omega))
        have hlt := M.rk_lt_of_ssubset (M.isFlat_inter ((M.mem_flats_iff).mp h1f) ((M.mem_flats_iff).mp h2f))
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
        have hge := M.rk_mono hPsub
        have heq : P = H₁ ∩ H₂ := M.eq_of_subset_of_rk_eq ((M.mem_flats_iff).mp hP3.1) hPsub (by omega)
        exact ⟨⟨⟨h1f, hr1⟩, ⟨h2f, hr2⟩⟩, hne, heq ▸ hPE2⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ P ∈ e2Planes M, (((hypsAbove M P) ×ˢ (hypsAbove M P)).filter (fun q => q.1 ≠ q.2)).card
            = ∑ _P ∈ e2Planes M, 2 := Finset.sum_congr rfl fun P hP => by
              have hd2 : (hypsAbove M P).card = 2 := (Finset.mem_filter.mp hP).2
              obtain ⟨A, B, hAB, hEq⟩ := Finset.card_eq_two.mp hd2
              rw [hEq]
              have hset : (({A, B} : Finset (Finset α)) ×ˢ ({A, B} : Finset (Finset α))).filter
                  (fun q => q.1 ≠ q.2) = {(A, B), (B, A)} := by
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
          _ = 2 * (e2Planes M).card := by simp [mul_comm]
    · intro P₁ h1 P₂ h2 hne
      refine Finset.disjoint_left.mpr fun ⟨H₁, H₂⟩ hm1 hm2 => ?_
      have ha1 := Finset.mem_filter.mp hm1
      have ha2 := Finset.mem_filter.mp hm2
      have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have hp2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have hH1 := (mem_hypsAbove_iff M).mp (Finset.mem_product.mp ha1.1).1
      have hH2 := (mem_hypsAbove_iff M).mp (Finset.mem_product.mp ha1.1).2
      have hH1' := (mem_hypsAbove_iff M).mp (Finset.mem_product.mp ha2.1).1
      have hH2' := (mem_hypsAbove_iff M).mp (Finset.mem_product.mp ha2.1).2
      dsimp only at ha1 ha2 hH1 hH2 hH1' hH2'
      have hne1 : H₁ ∩ H₂ ≠ H₁ := fun h => ha1.2 (M.eq_of_subset_of_rk_eq hH1.1
        (h ▸ Finset.inter_subset_right) (by omega))
      have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH1.1 hH2.1)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
      have hrP1 := hp1.2
      have hrP2 := hp2.2
      have hrH1 := hH1.2.1
      have hP1eq : P₁ = H₁ ∩ H₂ := M.eq_of_subset_of_rk_eq ((M.mem_flats_iff).mp hp1.1)
        (Finset.subset_inter hH1.2.2 hH2.2.2) (by have := M.rk_mono (Finset.subset_inter hH1.2.2 hH2.2.2); omega)
      have hP2eq : P₂ = H₁ ∩ H₂ := M.eq_of_subset_of_rk_eq ((M.mem_flats_iff).mp hp2.1)
        (Finset.subset_inter hH1'.2.2 hH2'.2.2) (by have := M.rk_mono (Finset.subset_inter hH1'.2.2 hH2'.2.2); omega)
      exact hne (hP1eq.trans hP2eq.symm)
  dsimp only [H4] at hLHS
  omega

/-- Every hyperplane `H` of a connected simple rank-5 matroid has `rk(Hᶜ) ≥ 2`, and if
`g2Deg M H ≥ 2` then `rk(Hᶜ) ∈ {2, 3}` (so `H` with `g2Deg M H ≥ 4` is in `𝒯₂^{≥4} ⊔ 𝒯₃^{≥4}`). -/
lemma rank5_compl_rk_bounds (M : FinMatroid α) (hr : M.rank = 5) (hconn : M.IsConnected)
    {H : Finset α} (hH : H ∈ M.flats.filter (fun H => M.rk H = 4)) :
    2 ≤ M.rk Hᶜ ∧ (2 ≤ g2Deg M H → M.rk Hᶜ = 2 ∨ M.rk Hᶜ = 3) := by
  have hh := Finset.mem_filter.mp hH
  have hH1 : 1 ≤ H.card := by have := M.rk_le_card H; omega
  have hHc1 : 1 ≤ Hᶜ.card := by
    by_contra h0
    have hce : Hᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hHu : H = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]; by_contra hx
      exact Finset.notMem_empty x (hce ▸ Finset.mem_compl.mpr hx)
    have hrH := hh.2
    rw [hHu] at hrH; change M.rank = 4 at hrH; omega
  have hc := hconn H hH1 hHc1
  refine ⟨by omega, fun hdeg => ?_⟩
  dsimp only [g2Deg] at hdeg
  obtain ⟨K₁, hK1, K₂, hK2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (g2Nbhd M H).card)
  have hsub1 := (g2_adj_compl_subset M hH hK1).1
  have hsub2 := (g2_adj_compl_subset M hH hK2).1
  have hk1 := Finset.mem_filter.mp (Finset.mem_filter.mp hK1).1
  have hk2 := Finset.mem_filter.mp (Finset.mem_filter.mp hK2).1
  have hne1 : K₁ ∩ K₂ ≠ K₁ := fun h => hne (M.eq_of_subset_of_rk_eq ((M.mem_flats_iff).mp hk1.1)
    (h ▸ Finset.inter_subset_right) (by omega))
  have hlt := M.rk_lt_of_ssubset (M.isFlat_inter ((M.mem_flats_iff).mp hk1.1) ((M.mem_flats_iff).mp hk2.1))
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne1⟩)
  have hle := M.rk_mono (Finset.subset_inter hsub1 hsub2)
  omega

/-- Helper: in a connected non-two-plane rank-5 matroid, no two flats of rank `≤ 3` cover `univ`. -/
lemma no_two_rk_le3_cover (M : FinMatroid α) (hr : M.rank = 5) (hconn : M.IsConnected)
    (hntp : ¬ M.IsTwoPlaneUnion) {F₁ F₂ : Finset α} (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂)
    (hr1 : M.rk F₁ ≤ 3) (hr2 : M.rk F₂ ≤ 3) (hu : F₁ ∪ F₂ = Finset.univ) : False := by
  have hsubm := M.rk_submod F₁ F₂
  rw [hu] at hsubm
  change M.rank + M.rk (F₁ ∩ F₂) ≤ M.rk F₁ + M.rk F₂ at hsubm
  by_cases hboth3 : M.rk F₁ = 3 ∧ M.rk F₂ = 3
  · exact hntp ⟨F₁, F₂, hF₁, hF₂, hboth3.1, hboth3.2, hu⟩
  · have hsum5 : M.rk F₁ + M.rk F₂ = 5 := by omega
    have hF1_pos : 1 ≤ F₁.card := by
      have hge2 : 2 ≤ M.rk F₁ := by omega
      have := M.rk_le_card F₁; omega
    have hF1c_sub : F₁ᶜ ⊆ F₂ := fun x hx => by
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h | h
      · exact ((Finset.mem_compl.mp hx) h).elim
      · exact h
    have hF1c_pos : 1 ≤ F₁ᶜ.card := by
      by_contra h0
      have hce : F₁ᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hEq : F₁ = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]; by_contra hx
        exact Finset.notMem_empty x (hce ▸ Finset.mem_compl.mpr hx)
      rw [hEq] at hr1; change M.rank ≤ 3 at hr1; omega
    have hc := hconn F₁ hF1_pos hF1c_pos
    have hle := M.rk_mono hF1c_sub
    omega

/-- **Lemma 5.1 (Disjointness and Structure of `𝒯₃^{≥4}` and `𝒯₂`):**
In any connected, non-two-plane simple rank-5 matroid `M`:
1. For `H ∈ 𝒯₃^{≥4}`, `P_H = cl(Hᶜ)` has `d₄(P_H) ≥ deg_{G₂}(H) ≥ 4` and `H = cl(P_Hᶜ)`.
2. For `H ∈ 𝒯₂`, `L_H = cl(Hᶜ)` has `H = cl(L_Hᶜ)`.
3. For distinct `H₁, H₂ ∈ 𝒯₂`, `rk(L_{H₁} ∪ L_{H₂}) = 4`, `L_{H₁} ∩ L_{H₂} = ∅`, `L_{H₁} ⊆ H₂`,
   `L_{H₂} ⊆ H₁`, `|𝒯₂| ≤ 3`, the sets `𝒫(H)` (`H ∈ 𝒯₂`) are pairwise disjoint, and disjoint
   from `{P_{H'} : H' ∈ 𝒯₃^{≥4}}`. -/
lemma lemma51_structure (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    (hconn : M.IsConnected) (hntp : ¬ M.IsTwoPlaneUnion) :
    (∀ H ∈ t3Ge4Set M,
      M.rk (M.cl Hᶜ) = 3 ∧
      g2Deg M H ≤ (hypsAbove M (M.cl Hᶜ)).card ∧
      M.cl (M.cl Hᶜ)ᶜ = H) ∧
    (∀ H ∈ t2Set M,
      M.rk (M.cl Hᶜ) = 2 ∧
      M.cl (M.cl Hᶜ)ᶜ = H) ∧
    (∀ H₁ ∈ t2Set M, ∀ H₂ ∈ t2Set M, H₁ ≠ H₂ →
      M.rk (M.cl H₁ᶜ ∪ M.cl H₂ᶜ) = 4 ∧
      M.cl H₁ᶜ ∩ M.cl H₂ᶜ = ∅ ∧
      M.cl H₁ᶜ ⊆ H₂ ∧
      M.cl H₂ᶜ ⊆ H₁ ∧
      Disjoint (planesAbove M (M.cl H₁ᶜ)) (planesAbove M (M.cl H₂ᶜ))) ∧
    (t2Set M).card ≤ 3 ∧
    (∀ H₁ ∈ t2Set M, ∀ H₂ ∈ t3Ge4Set M, M.cl H₂ᶜ ∉ planesAbove M (M.cl H₁ᶜ)) := by
  have hpart1 : ∀ H ∈ t3Ge4Set M,
      M.rk (M.cl Hᶜ) = 3 ∧ g2Deg M H ≤ (hypsAbove M (M.cl Hᶜ)).card ∧ M.cl (M.cl Hᶜ)ᶜ = H := by
    intro H hH
    have hm := Finset.mem_filter.mp hH
    have hh := Finset.mem_filter.mp hm.1
    have hHf := (M.mem_flats_iff).mp hh.1
    have hrP : M.rk (M.cl Hᶜ) = 3 := by rw [M.rk_cl, hm.2.1]
    have hnbhd_sub : g2Nbhd M H ⊆ hypsAbove M (M.cl Hᶜ) := by
      intro K hK
      have hk := Finset.mem_filter.mp (Finset.mem_filter.mp hK).1
      exact (mem_hypsAbove_iff M).mpr ⟨(M.mem_flats_iff).mp hk.1, hk.2, (g2_adj_compl_subset M hm.1 hK).2⟩
    have hPc_sub : (M.cl Hᶜ)ᶜ ⊆ H := fun x hx => by
      by_contra hxH; exact (Finset.mem_compl.mp hx) (M.subset_cl Hᶜ (Finset.mem_compl.mpr hxH))
    have hPc_rk : M.rk (M.cl Hᶜ)ᶜ = 4 := by
      have hle4 : M.rk (M.cl Hᶜ)ᶜ ≤ 4 := hh.2 ▸ M.rk_mono hPc_sub
      by_contra hne4
      have hu : M.cl Hᶜ ∪ M.cl (M.cl Hᶜ)ᶜ = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ M.cl Hᶜ
        · exact Or.inl hx
        · exact Or.inr (M.subset_cl _ (Finset.mem_compl.mpr hx))
      exact no_two_rk_le3_cover M hr hconn hntp (M.isFlat_cl _) (M.isFlat_cl _)
        (by omega) (by rw [M.rk_cl]; omega) hu
    have hcl_eq : M.cl (M.cl Hᶜ)ᶜ = H := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hHf hPc_sub) (by rw [M.rk_cl, hPc_rk, hh.2])
    exact ⟨hrP, Finset.card_le_card hnbhd_sub, hcl_eq⟩
  have hpart2 : ∀ H ∈ t2Set M, M.rk (M.cl Hᶜ) = 2 ∧ M.cl (M.cl Hᶜ)ᶜ = H := by
    intro H hH
    have hm := Finset.mem_filter.mp hH
    have hh := Finset.mem_filter.mp hm.1
    have hHf := (M.mem_flats_iff).mp hh.1
    have hrL : M.rk (M.cl Hᶜ) = 2 := by rw [M.rk_cl, hm.2]
    have hLc_sub : (M.cl Hᶜ)ᶜ ⊆ H := fun x hx => by
      by_contra hxH; exact (Finset.mem_compl.mp hx) (M.subset_cl Hᶜ (Finset.mem_compl.mpr hxH))
    have hLc_rk : M.rk (M.cl Hᶜ)ᶜ = 4 := by
      have hle4 : M.rk (M.cl Hᶜ)ᶜ ≤ 4 := hh.2 ▸ M.rk_mono hLc_sub
      by_contra hne4
      have hu : M.cl Hᶜ ∪ M.cl (M.cl Hᶜ)ᶜ = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ M.cl Hᶜ
        · exact Or.inl hx
        · exact Or.inr (M.subset_cl _ (Finset.mem_compl.mpr hx))
      exact no_two_rk_le3_cover M hr hconn hntp (M.isFlat_cl _) (M.isFlat_cl _)
        (by omega) (by rw [M.rk_cl]; omega) hu
    have hcl_eq : M.cl (M.cl Hᶜ)ᶜ = H := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hHf hLc_sub) (by rw [M.rk_cl, hLc_rk, hh.2])
    exact ⟨hrL, hcl_eq⟩
  have hpart3 : ∀ H₁ ∈ t2Set M, ∀ H₂ ∈ t2Set M, H₁ ≠ H₂ →
      M.rk (M.cl H₁ᶜ ∪ M.cl H₂ᶜ) = 4 ∧ M.cl H₁ᶜ ∩ M.cl H₂ᶜ = ∅ ∧
      M.cl H₁ᶜ ⊆ H₂ ∧ M.cl H₂ᶜ ⊆ H₁ ∧
      Disjoint (planesAbove M (M.cl H₁ᶜ)) (planesAbove M (M.cl H₂ᶜ)) := by
    intro H₁ h1 H₂ h2 hne
    have h1m := Finset.mem_filter.mp h1; have h1h := Finset.mem_filter.mp h1m.1
    have h2m := Finset.mem_filter.mp h2; have h2h := Finset.mem_filter.mp h2m.1
    have h1f := (M.mem_flats_iff).mp h1h.1; have h2f := (M.mem_flats_iff).mp h2h.1
    have hrL1 : M.rk (M.cl H₁ᶜ) = 2 := (hpart2 H₁ h1).1
    have hrL2 : M.rk (M.cl H₂ᶜ) = 2 := (hpart2 H₂ h2).1
    have hne_i : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq h1f (h ▸ Finset.inter_subset_right) (by omega))
    have hi_le3 : M.rk (H₁ ∩ H₂) ≤ 3 := by
      have := M.rk_lt_of_ssubset (M.isFlat_inter h1f h2f)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_i⟩)
      omega
    have hu_cov : (H₁ ∩ H₂) ∪ M.cl (M.cl H₁ᶜ ∪ M.cl H₂ᶜ) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_univ, iff_true]
      by_cases hx1 : x ∈ H₁
      · by_cases hx2 : x ∈ H₂
        · exact Or.inl ⟨hx1, hx2⟩
        · exact Or.inr (M.subset_cl _ (Finset.mem_union_right _ (M.subset_cl _ (Finset.mem_compl.mpr hx2))))
      · exact Or.inr (M.subset_cl _ (Finset.mem_union_left _ (M.subset_cl _ (Finset.mem_compl.mpr hx1))))
    have hrU_le4 : M.rk (M.cl H₁ᶜ ∪ M.cl H₂ᶜ) ≤ 4 := by
      have := M.rk_submod (M.cl H₁ᶜ) (M.cl H₂ᶜ); omega
    have hrU : M.rk (M.cl H₁ᶜ ∪ M.cl H₂ᶜ) = 4 := by
      by_contra hne4
      exact no_two_rk_le3_cover M hr hconn hntp (M.isFlat_inter h1f h2f) (M.isFlat_cl _)
        hi_le3 (by rw [M.rk_cl]; omega) hu_cov
    have hdisjL : M.cl H₁ᶜ ∩ M.cl H₂ᶜ = ∅ := by
      have hsubm := M.rk_submod (M.cl H₁ᶜ) (M.cl H₂ᶜ)
      have hr0 : M.rk (M.cl H₁ᶜ ∩ M.cl H₂ᶜ) = 0 := by omega
      exact (simple_rk_eq_zero_iff M hS (M.isFlat_inter (M.isFlat_cl _) (M.isFlat_cl _))).mp hr0
    have h1in2 : M.cl H₁ᶜ ⊆ H₂ := M.cl_subset_of_isFlat h2f fun x hx => by
      by_contra hx2
      exact Finset.notMem_empty x
        (hdisjL ▸ Finset.mem_inter.mpr ⟨M.subset_cl _ hx, M.subset_cl _ (Finset.mem_compl.mpr hx2)⟩)
    have h2in1 : M.cl H₂ᶜ ⊆ H₁ := M.cl_subset_of_isFlat h1f fun x hx => by
      by_contra hx1
      exact Finset.notMem_empty x
        (hdisjL ▸ Finset.mem_inter.mpr ⟨M.subset_cl _ (Finset.mem_compl.mpr hx1), M.subset_cl _ hx⟩)
    have hdisjP : Disjoint (planesAbove M (M.cl H₁ᶜ)) (planesAbove M (M.cl H₂ᶜ)) :=
      Finset.disjoint_left.mpr fun P hp1 hp2 => by
        have hP1 := (mem_planesAbove_iff M).mp hp1
        have hP2 := (mem_planesAbove_iff M).mp hp2
        have := M.rk_mono (Finset.union_subset hP1.2.2 hP2.2.2); omega
    exact ⟨hrU, hdisjL, h1in2, h2in1, hdisjP⟩
  have hcard3 : (t2Set M).card ≤ 3 := by
    by_contra hgt
    obtain ⟨H₁, h1, H₂, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (t2Set M).card)
    have hcard_er : (((t2Set M).erase H₁).erase H₂).card ≥ 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, h2⟩), Finset.card_erase_of_mem h1]
      omega
    obtain ⟨H₃, h3', H₄, h4', h34⟩ := Finset.one_lt_card.mp (by omega : 1 < (((t2Set M).erase H₁).erase H₂).card)
    have h32 := Finset.mem_erase.mp h3'; have h31 := Finset.mem_erase.mp h32.2
    have h42 := Finset.mem_erase.mp h4'; have h41 := Finset.mem_erase.mp h42.2
    have h3in1 := (hpart3 H₃ h31.2 H₁ h1 h31.1).2.2.1
    have h3in2 := (hpart3 H₃ h31.2 H₂ h2 h32.1).2.2.1
    have h4in1 := (hpart3 H₄ h41.2 H₁ h1 h41.1).2.2.1
    have h4in2 := (hpart3 H₄ h41.2 H₂ h2 h42.1).2.2.1
    have hsub : M.cl H₃ᶜ ∪ M.cl H₄ᶜ ⊆ H₁ ∩ H₂ :=
      Finset.union_subset (Finset.subset_inter h3in1 h3in2) (Finset.subset_inter h4in1 h4in2)
    have h1h := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
    have h2h := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
    have h1f := (M.mem_flats_iff).mp h1h.1; have h2f := (M.mem_flats_iff).mp h2h.1
    have hne_i : H₁ ∩ H₂ ≠ H₁ := fun h => h12 (M.eq_of_subset_of_rk_eq h1f (h ▸ Finset.inter_subset_right) (by omega))
    have hlt := M.rk_lt_of_ssubset (M.isFlat_inter h1f h2f)
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_i⟩)
    have hr34 := (hpart3 H₃ h31.2 H₄ h41.2 h34).1
    have := M.rk_mono hsub; omega
  have hdisjT3 : ∀ H₁ ∈ t2Set M, ∀ H₂ ∈ t3Ge4Set M, M.cl H₂ᶜ ∉ planesAbove M (M.cl H₁ᶜ) := by
    intro H₁ h1 H₂ h2 hmem
    have h1m := Finset.mem_filter.mp h1; have h1h := Finset.mem_filter.mp h1m.1
    have h2m := Finset.mem_filter.mp h2; have h2h := Finset.mem_filter.mp h2m.1
    have hne : H₁ ≠ H₂ := fun h => by rw [h] at h1m; omega
    have h1f := (M.mem_flats_iff).mp h1h.1; have h2f := (M.mem_flats_iff).mp h2h.1
    have hne_i : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq h1f (h ▸ Finset.inter_subset_right) (by omega))
    have hi_le3 : M.rk (H₁ ∩ H₂) ≤ 3 := by
      have := M.rk_lt_of_ssubset (M.isFlat_inter h1f h2f)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_i⟩)
      omega
    have hL1_in_P : M.cl H₁ᶜ ⊆ M.cl H₂ᶜ := ((mem_planesAbove_iff M).mp hmem).2.2
    have hu_cov : M.cl H₂ᶜ ∪ (H₁ ∩ H₂) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_univ, iff_true]
      by_cases hx2 : x ∈ H₂
      · by_cases hx1 : x ∈ H₁
        · exact Or.inr ⟨hx1, hx2⟩
        · exact Or.inl (hL1_in_P (M.subset_cl _ (Finset.mem_compl.mpr hx1)))
      · exact Or.inl (M.subset_cl _ (Finset.mem_compl.mpr hx2))
    exact no_two_rk_le3_cover M hr hconn hntp (M.isFlat_cl _) (M.isFlat_inter h1f h2f)
      (by rw [M.rk_cl, h2m.2.1]) hi_le3 hu_cov
  exact ⟨hpart1, hpart2, hpart3, hcard3, hdisjT3⟩

/-! ### 4. Exact Integer Assembly Bound `4 * Margin ≤ Δ₅(M)` (Eq. (6)–(7)) -/

/-- `4 * Δ(H)` (integer-scaled Eq. (7)) for a Type-2 hyperplane `H ∈ 𝒯₂^{≥4}(M)`. -/
noncomputable def fourDelta (M : FinMatroid α) (H : Finset α) : ℤ :=
  let L := M.cl Hᶜ
  let b := ((hypsAbove M L).card : ℤ)
  let e2 := (((planesAbove M L).filter (fun P => (hypsAbove M P).card = 2)).card : ℤ)
  let n3 := (((planesAbove M L).filter (fun P => (hypsAbove M P).card = 3)).card : ℤ)
  b * (b - 5) + 2 * e2 - 2 * n3 + (if L ∈ u4Set M then 2 else 0) - ((g2Deg M H : ℤ) - 3)

/-- Integer form of `2 * C(n, 2) = n² - n`. -/
private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := by
  have h : 2 * Nat.choose n 2 = n * (n - 1) := two_mul_choose_two n
  have hz : (2 * Nat.choose n 2 : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast h
  cases n with
  | zero => simp
  | succ k => push_cast at hz ⊢; linarith only [hz]

/-- Local pair identity for any Type-2 hyperplane `H ∈ 𝒯₂^{≥4}(M)` with line `L = cl(Hᶜ)`. -/
private lemma t2_local_pair_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {L : Finset α} (hL : M.IsFlat L) (hrL : M.rk L = 2) :
    let d4 := fun P : Finset α => (hypsAbove M P).card
    (∑ P ∈ (planesAbove M L).filter (fun P => 3 ≤ d4 P), (2 * (Nat.choose (d4 P) 2 : ℤ) - 4)) +
    (2 * (lineHypPairs M L : ℤ) -
      4 * (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ))) =
    ((hypsAbove M L).card : ℤ) * (((hypsAbove M L).card : ℤ) - 5) +
    2 * (((planesAbove M L).filter (fun P => d4 P = 2)).card : ℤ) := by
  intro d4
  have hloc := rank5_line_local_pair_partition M hS hr hL hrL
  set b := (hypsAbove M L).card
  set PL := planesAbove M L
  set e2L := (PL.filter (fun P => d4 P = 2)).card
  set Pge3 := PL.filter (fun P => 3 ≤ d4 P)
  have hPL_part : PL.filter (fun P => d4 P = 2) ∪ Pge3 = PL := by
    ext P; simp only [Pge3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hp := (mem_planesAbove_iff M).mp h
      have heq : hypsAbove M P = M.slice P Finset.univ 1 := by
        ext K; simp only [hypsAbove, M.mem_slice_iff, Finset.mem_filter, M.mem_flats_iff,
          Finset.subset_univ, true_and, hp.2.1]; tauto
      have h2 : 2 ≤ d4 P := by
        show 2 ≤ (hypsAbove M P).card; rw [heq]
        exact M.card_slice_one_ge_two hp.1 M.isFlat_univ (Finset.subset_univ P)
          (by change 2 ≤ M.rank - M.rk P; omega)
      by_cases he : d4 P = 2
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, by omega⟩
  have hPL_disj : Disjoint (PL.filter (fun P => d4 P = 2)) Pge3 :=
    Finset.disjoint_left.mpr fun P h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hPL_card : (PL.card : ℤ) = (e2L : ℤ) + (Pge3.card : ℤ) := by
    rw [← hPL_part, Finset.card_union_of_disjoint hPL_disj]; push_cast; rfl
  have h2ch_b : 2 * (Nat.choose b 2 : ℤ) = (b : ℤ) ^ 2 - (b : ℤ) := two_mul_choose_two_int b
  have hloc_z :
      (b : ℤ) ^ 2 - (b : ℤ) =
      2 * (lineHypPairs M L : ℤ) + 2 * (e2L : ℤ) +
      2 * (∑ P ∈ Pge3, (Nat.choose (d4 P) 2 : ℤ)) := by
    have h1 : (2 * Nat.choose b 2 : ℤ) =
        (2 * (lineHypPairs M L + e2L + ∑ P ∈ Pge3, Nat.choose (d4 P) 2) : ℤ) := by
      exact_mod_cast congrArg (2 * ·) hloc
    push_cast at h1; linarith only [h1, h2ch_b]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hPL_card]
  linarith only [hloc_z]

/-- **Eq. (6)–(7) Integer Assembly Bound:** For every connected, non-two-plane simple rank-5
matroid `M`,
`5 + ∑_{deg ≤ 2} (3 - deg) + ∑_{H ∈ T₃^{≥4}} (d_H² - 2 d_H - 1) + ∑_{H ∈ T₂^{≥4}} 4 Δ(H) ≤ Δ₅(M)`. -/
theorem four_margin_le_disc (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    (hconn : M.IsConnected) (hntp : ¬ M.IsTwoPlaneUnion) :
    5 +
    (∑ K ∈ (M.flats.filter (fun H => M.rk H = 4)).filter (fun K => g2Deg M K ≤ 2),
      (3 - (g2Deg M K : ℤ))) +
    (∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) ^ 2 - 2 * (g2Deg M H : ℤ) - 1)) +
    (∑ H ∈ t2Ge4Set M, fourDelta M H) ≤
      M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  set H4 := M.flats.filter (fun H => M.rk H = 4)
  set P3 := M.flats.filter (fun P => M.rk P = 3)
  set L2 := M.flats.filter (fun L => M.rk L = 2)
  let d4 (P : Finset α) : ℕ := (hypsAbove M P).card
  set E2 := e2Planes M
  set Ege3 := P3.filter (fun P => 3 ≤ d4 P)
  obtain ⟨h51_1, h51_2, h51_3, _, h51_disj3⟩ := lemma51_structure M hS hr hconn hntp
  -- 1. Injectivity of `H ↦ M.cl Hᶜ` on `t3Ge4Set M` and `t2Ge4Set M`.
  have hinj_T3 : Set.InjOn (fun H => M.cl Hᶜ) ((t3Ge4Set M : Finset (Finset α)) : Set (Finset α)) :=
    fun H₁ h1 H₂ h2 heq => by
      dsimp only at heq
      rw [← (h51_1 H₁ h1).2.2, ← (h51_1 H₂ h2).2.2, heq]
  have hinj_T2 : Set.InjOn (fun H => M.cl Hᶜ) ((t2Ge4Set M : Finset (Finset α)) : Set (Finset α)) :=
    fun H₁ h1 H₂ h2 heq => by
      dsimp only at heq
      have h1' := (Finset.mem_filter.mp h1).1
      have h2' := (Finset.mem_filter.mp h2).1
      rw [← (h51_2 H₁ h1').2, ← (h51_2 H₂ h2').2, heq]
  -- 2. Partition `Ege3 = P_T2 ⊔ P_T3 ⊔ P_rem` and `L2 = L2_sp ⊔ L2_rem`.
  let L2_sp := (t2Ge4Set M).image (fun H => M.cl Hᶜ)
  let P_T2 := (t2Ge4Set M).biUnion (fun H => (planesAbove M (M.cl Hᶜ)).filter (fun P => 3 ≤ d4 P))
  let P_T3 := (t3Ge4Set M).image (fun H => M.cl Hᶜ)
  let P_rem := Ege3 \ (P_T2 ∪ P_T3)
  have hL2_sp_sub : L2_sp ⊆ L2 := fun L hL => by
    rcases Finset.mem_image.mp hL with ⟨H, hH, rfl⟩
    exact Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr (M.isFlat_cl _),
      (h51_2 H (Finset.mem_filter.mp hH).1).1⟩
  have hPT2_sub : P_T2 ⊆ Ege3 := Finset.biUnion_subset.mpr fun H _ P hP => by
    have hp := Finset.mem_filter.mp hP
    have hpl := (mem_planesAbove_iff M).mp hp.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hpl.1, hpl.2.1⟩, hp.2⟩
  have hPT3_sub : P_T3 ⊆ Ege3 := fun P hP => by
    rcases Finset.mem_image.mp hP with ⟨H, hH, rfl⟩
    have hm := h51_1 H hH
    have hd4H : 4 ≤ g2Deg M H := (Finset.mem_filter.mp hH).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr (M.isFlat_cl _), hm.1⟩,
      by show 3 ≤ (hypsAbove M (M.cl Hᶜ)).card; omega⟩
  have hPT2_pw : Set.PairwiseDisjoint ((t2Ge4Set M : Finset (Finset α)) : Set (Finset α))
      (fun H => (planesAbove M (M.cl Hᶜ)).filter (fun P => 3 ≤ d4 P)) :=
    fun H₁ h1 H₂ h2 hne =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (h51_3 H₁ (Finset.mem_filter.mp h1).1 H₂ (Finset.mem_filter.mp h2).1 hne).2.2.2.2
  have hPT2_PT3_disj : Disjoint P_T2 P_T3 := Finset.disjoint_left.mpr fun P h1 h2 => by
    rcases Finset.mem_biUnion.mp h1 with ⟨H₁, hH₁, hP1⟩
    rcases Finset.mem_image.mp h2 with ⟨H₂, hH₂, rfl⟩
    exact h51_disj3 H₁ (Finset.mem_filter.mp hH₁).1 H₂ hH₂ (Finset.mem_filter.mp hP1).1
  have hPT3_no_p3 : Disjoint P_T3 (p3Set M) := Finset.disjoint_left.mpr fun P h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨H, hH, rfl⟩
    have hm := h51_1 H hH
    have hd4H : 4 ≤ g2Deg M H := (Finset.mem_filter.mp hH).2.2
    have h3 := ((mem_p3Set_iff M).mp h2).2.2
    omega
  -- 3. Start from `2 * (Eq. (5))` in `ℤ`:
  have hpart5 := rank5_hyperplane_pair_partition M hS hr
  have h2ch_W4 : 2 * (Nat.choose H4.card 2 : ℤ) = (H4.card : ℤ) ^ 2 - (H4.card : ℤ) :=
    two_mul_choose_two_int H4.card
  have hpart5_z :
      2 * (E2.card : ℤ) +
      2 * (∑ P ∈ Ege3, (Nat.choose (d4 P) 2 : ℤ)) +
      2 * (∑ L ∈ L2, (lineHypPairs M L : ℤ)) ≤
      (H4.card : ℤ) ^ 2 - (H4.card : ℤ) := by
    have h1 : (2 * (E2.card + (∑ P ∈ Ege3, Nat.choose (d4 P) 2) + (∑ L ∈ L2, lineHypPairs M L)) : ℤ) ≤
        (2 * Nat.choose H4.card 2 : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hpart5
    push_cast at h1
    linarith only [h1, h2ch_W4]
  -- 4. Express `4 * z₂(M)` via `P3 = E2 ⊔ Ege3` and `L2`:
  have hP3_card_eq : (P3.card : ℤ) = (E2.card : ℤ) + (Ege3.card : ℤ) := by
    have hpart : E2 ∪ Ege3 = P3 := by
      ext P; simp only [E2, Ege3, e2Planes, P3, d4, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have heq : hypsAbove M P = M.slice P Finset.univ 1 := by
          ext H; simp only [hypsAbove, M.mem_slice_iff, Finset.mem_filter, M.mem_flats_iff,
            Finset.subset_univ, true_and, h.2]; tauto
        have h2 : 2 ≤ (hypsAbove M P).card := by
          rw [heq]
          exact M.card_slice_one_ge_two ((M.mem_flats_iff).mp h.1) M.isFlat_univ (Finset.subset_univ P)
            (by change 2 ≤ M.rank - M.rk P; omega)
        by_cases he : (hypsAbove M P).card = 2
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint E2 Ege3 := Finset.disjoint_left.mpr fun P h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      dsimp only [d4] at h2'
      omega
    rw [← hpart, Finset.card_union_of_disjoint hdisj]; push_cast; rfl
  have hz1_eq : M.zPoly.coeff 1 = (H4.card : ℤ) := simple_rank5_z1_eq M hS hr
  have hz2_eq : M.zPoly.coeff 2 = (E2.card : ℤ) + (Ege3.card : ℤ) +
      ∑ L ∈ L2, (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ)) := by
    rw [simple_rank5_z2_eq M hS hr, ← hP3_card_eq]; rfl
  have hmaster :
      5 + (3 * (H4.card : ℤ) - 2 * (E2.card : ℤ)) +
      (∑ P ∈ Ege3, (2 * (Nat.choose (d4 P) 2 : ℤ) - 4)) +
      (∑ L ∈ L2, (2 * (lineHypPairs M L : ℤ) -
        4 * (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ)))) ≤
      M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
    rw [hz1_eq, hz2_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hpart5_z]
  -- 5. Bound each of the 3 split sums!
  have hhand_z :
      3 * (H4.card : ℤ) - 2 * (E2.card : ℤ) =
      (∑ K ∈ H4.filter (fun K => g2Deg M K ≤ 2), (3 - (g2Deg M K : ℤ))) -
      (∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) - 3)) -
      (∑ H ∈ t2Ge4Set M, ((g2Deg M H : ℤ) - 3)) := by
    have hhs : (2 * (E2.card : ℤ)) = ∑ K ∈ H4, (g2Deg M K : ℤ) := by
      have := rank5_g2_handshake M; exact_mod_cast this.symm
    have h3W : 3 * (H4.card : ℤ) - ∑ K ∈ H4, (g2Deg M K : ℤ) =
        ∑ K ∈ H4, (3 - (g2Deg M K : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hhs, h3W]
    let Hle2 := H4.filter (fun K => g2Deg M K ≤ 2)
    let Heq3 := H4.filter (fun K => g2Deg M K = 3)
    have hpart_H4 : H4 = Hle2 ∪ Heq3 ∪ t3Ge4Set M ∪ t2Ge4Set M := by
      ext K
      simp only [Hle2, Heq3, t3Ge4Set, t2Ge4Set, t2Set, H4, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hK
        by_cases hd2 : g2Deg M K ≤ 2
        · exact Or.inl (Or.inl (Or.inl ⟨hK, hd2⟩))
        · by_cases hd3 : g2Deg M K = 3
          · exact Or.inl (Or.inl (Or.inr ⟨hK, hd3⟩))
          · have hd4 : 4 ≤ g2Deg M K := by omega
            rcases (rank5_compl_rk_bounds M hr hconn (Finset.mem_filter.mpr hK)).2 (by omega) with hr2 | hr3
            · exact Or.inr ⟨⟨hK, hr2⟩, hd4⟩
            · exact Or.inl (Or.inr ⟨hK, hr3, hd4⟩)
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨⟨h, _⟩, _⟩) <;> exact h
    have hd1 : Disjoint Hle2 Heq3 := Finset.disjoint_left.mpr fun K h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (Hle2 ∪ Heq3) (t3Ge4Set M) := Finset.disjoint_left.mpr fun K h1 h2 => by
      have := (Finset.mem_filter.mp h2).2.2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hd3 : Disjoint (Hle2 ∪ Heq3 ∪ t3Ge4Set M) (t2Ge4Set M) := Finset.disjoint_left.mpr fun K h1 h2 => by
      have h2m := Finset.mem_filter.mp h2
      have h2r := (Finset.mem_filter.mp h2m.1).2
      rcases Finset.mem_union.mp h1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h | h
        · have := (Finset.mem_filter.mp h).2; omega
        · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h3).2.1; omega
    have hsum3 : ∑ K ∈ Heq3, (3 - (g2Deg M K : ℤ)) = 0 :=
      Finset.sum_eq_zero fun K hK => by have := (Finset.mem_filter.mp hK).2; omega
    conv_lhs => rw [hpart_H4]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, hsum3, add_zero]
    have hneg : ∀ S : Finset (Finset α),
        ∑ K ∈ S, (3 - (g2Deg M K : ℤ)) = - ∑ K ∈ S, ((g2Deg M K : ℤ) - 3) := by
      intro S; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun K _ => by ring
    rw [hneg (t3Ge4Set M), hneg (t2Ge4Set M)]; ring
  have hEge3_split :
      ∑ P ∈ Ege3, (2 * (Nat.choose (d4 P) 2 : ℤ) - 4) =
      (∑ H ∈ t2Ge4Set M, ∑ P ∈ (planesAbove M (M.cl Hᶜ)).filter (fun P => 3 ≤ d4 P),
        (2 * (Nat.choose (d4 P) 2 : ℤ) - 4)) +
      (∑ H ∈ t3Ge4Set M, (2 * (Nat.choose (d4 (M.cl Hᶜ)) 2 : ℤ) - 4)) +
      (∑ P ∈ P_rem, (2 * (Nat.choose (d4 P) 2 : ℤ) - 4)) := by
    have hun : P_T2 ∪ P_T3 ∪ P_rem = Ege3 := Finset.union_sdiff_of_subset (Finset.union_subset hPT2_sub hPT3_sub)
    conv_lhs => rw [← hun]
    rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hPT2_PT3_disj,
      Finset.sum_biUnion hPT2_pw, Finset.sum_image hinj_T3]
  have hL2_split :
      ∑ L ∈ L2, (2 * (lineHypPairs M L : ℤ) - 4 * (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ))) =
      (∑ H ∈ t2Ge4Set M, (2 * (lineHypPairs M (M.cl Hᶜ) : ℤ) -
        4 * (((hypsAbove M (M.cl Hᶜ)).card : ℤ) - ((planesAbove M (M.cl Hᶜ)).card : ℤ)))) +
      (∑ L ∈ L2 \ L2_sp, (2 * (lineHypPairs M L : ℤ) -
        4 * (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ)))) := by
    have hun : L2_sp ∪ (L2 \ L2_sp) = L2 := Finset.union_sdiff_of_subset hL2_sp_sub
    conv_lhs => rw [← hun]
    rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_image hinj_T2]
  have hPT3_lb :
      ∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) ^ 2 - (g2Deg M H : ℤ) - 4) ≤
      ∑ H ∈ t3Ge4Set M, (2 * (Nat.choose (d4 (M.cl Hᶜ)) 2 : ℤ) - 4) := by
    refine Finset.sum_le_sum fun H hH => ?_
    have hdeg_le : g2Deg M H ≤ d4 (M.cl Hᶜ) := (h51_1 H hH).2.1
    rw [two_mul_choose_two_int (d4 (M.cl Hᶜ))]
    have hle_z : (g2Deg M H : ℤ) ≤ (d4 (M.cl Hᶜ) : ℤ) := by exact_mod_cast hdeg_le
    have hge4_z : (4 : ℤ) ≤ (g2Deg M H : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hH).2.2
    nlinarith only [hle_z, hge4_z]
  have hT2_local_eq : ∀ H ∈ t2Ge4Set M,
      (∑ P ∈ (planesAbove M (M.cl Hᶜ)).filter (fun P => 3 ≤ d4 P), (2 * (Nat.choose (d4 P) 2 : ℤ) - 4)) +
      (2 * (lineHypPairs M (M.cl Hᶜ) : ℤ) -
        4 * (((hypsAbove M (M.cl Hᶜ)).card : ℤ) - ((planesAbove M (M.cl Hᶜ)).card : ℤ))) =
      ((hypsAbove M (M.cl Hᶜ)).card : ℤ) * (((hypsAbove M (M.cl Hᶜ)).card : ℤ) - 5) +
      2 * (((planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 2)).card : ℤ) := fun H hH =>
    t2_local_pair_eq M hS hr (M.isFlat_cl Hᶜ) (h51_2 H (Finset.mem_filter.mp hH).1).1
  have hPrem_lb : 2 * ((P_rem ∩ p3Set M).card : ℤ) ≤
      ∑ P ∈ P_rem, (2 * (Nat.choose (d4 P) 2 : ℤ) - 4) := by
    have h1 : ∑ P ∈ P_rem, (if P ∈ p3Set M then (2 : ℤ) else 0) ≤
        ∑ P ∈ P_rem, (2 * (Nat.choose (d4 P) 2 : ℤ) - 4) := by
      refine Finset.sum_le_sum fun P hP => ?_
      have hge3 : 3 ≤ d4 P := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).2
      rw [two_mul_choose_two_int (d4 P)]
      have h3z : (3 : ℤ) ≤ (d4 P : ℤ) := by exact_mod_cast hge3
      split_ifs <;> nlinarith only [h3z]
    have h2 : ∑ P ∈ P_rem, (if P ∈ p3Set M then (2 : ℤ) else 0) = 2 * ((P_rem ∩ p3Set M).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hset : P_rem.filter (fun P => P ∈ p3Set M) = P_rem ∩ p3Set M := by
        ext P; simp [Finset.mem_filter, Finset.mem_inter]
      rw [hset]; ring
    linarith only [h1, h2]
  have hL2rem_lb : -2 * (((u4Set M) \ L2_sp).card : ℤ) ≤
      ∑ L ∈ L2 \ L2_sp, (2 * (lineHypPairs M L : ℤ) -
        4 * (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ))) := by
    have h1 : ∑ L ∈ L2 \ L2_sp, (if L ∈ u4Set M then (-2 : ℤ) else 0) ≤
        ∑ L ∈ L2 \ L2_sp, (2 * (lineHypPairs M L : ℤ) -
          4 * (((hypsAbove M L).card : ℤ) - ((planesAbove M L).card : ℤ))) := by
      refine Finset.sum_le_sum fun L hL => ?_
      have hl := Finset.mem_filter.mp (Finset.mem_sdiff.mp hL).1
      have hbd := rank5_line_p1_bound M hS hr ((M.mem_flats_iff).mp hl.1) hl.2
      split_ifs at hbd ⊢ <;> linarith only [hbd]
    have h2 : ∑ L ∈ L2 \ L2_sp, (if L ∈ u4Set M then (-2 : ℤ) else 0) =
        -2 * (((u4Set M) \ L2_sp).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hset : (L2 \ L2_sp).filter (fun L => L ∈ u4Set M) = (u4Set M) \ L2_sp := by
        ext L; simp only [Finset.mem_filter, Finset.mem_sdiff, L2]
        constructor
        · rintro ⟨⟨_, hnot⟩, hu4⟩; exact ⟨hu4, hnot⟩
        · rintro ⟨hu4, hnot⟩
          have h := (mem_u4Set_iff M).mp hu4
          exact ⟨⟨⟨(M.mem_flats_iff).mpr h.1, h.2.1⟩, hnot⟩, hu4⟩
      rw [hset]; ring
    linarith only [h1, h2]
  have hp41 : ((u4Set M).card : ℤ) ≤ ((p3Set M).card : ℤ) := by
    have h := rank5_u4_le_p3 M hS hr
    exact_mod_cast h
  have hp3_split : ((p3Set M).card : ℤ) =
      ((P_rem ∩ p3Set M).card : ℤ) +
      ∑ H ∈ t2Ge4Set M, (((planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 3)).card : ℤ) := by
    have hsub : p3Set M ⊆ Ege3 := fun P hP => by
      have hp := (mem_p3Set_iff M).mp hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hp.1, hp.2.1⟩,
        by show 3 ≤ (hypsAbove M P).card; omega⟩
    have hun : P_rem ∩ p3Set M ∪ P_T2 ∩ p3Set M = p3Set M := by
      ext P; simp only [Finset.mem_union, Finset.mem_inter, P_rem, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hP
        by_cases h2 : P ∈ P_T2
        · exact Or.inr ⟨h2, hP⟩
        · left
          refine ⟨⟨hsub hP, fun hU => ?_⟩, hP⟩
          rcases hU with h2' | h3'
          · exact h2 h2'
          · exact Finset.disjoint_left.mp hPT3_no_p3 h3' hP
    have hdisj : Disjoint (P_rem ∩ p3Set M) (P_T2 ∩ p3Set M) :=
      Finset.disjoint_left.mpr fun P h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2
          (Finset.mem_union_left P_T3 (Finset.mem_inter.mp h2).1)
    have hPT2_p3 : P_T2 ∩ p3Set M =
        (t2Ge4Set M).biUnion (fun H => (planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 3)) := by
      ext P; simp only [Finset.mem_inter, P_T2, Finset.mem_biUnion, Finset.mem_filter, mem_p3Set_iff M]
      constructor
      · rintro ⟨⟨H, hH, hPpl, _⟩, ⟨_, _, hd3⟩⟩
        exact ⟨H, hH, hPpl, hd3⟩
      · rintro ⟨H, hH, hPpl, hd3⟩
        have hpm := (mem_planesAbove_iff M).mp hPpl
        exact ⟨⟨H, hH, hPpl, by omega⟩, ⟨hpm.1, hpm.2.1, hd3⟩⟩
    have hpw3 : Set.PairwiseDisjoint ((t2Ge4Set M : Finset (Finset α)) : Set (Finset α))
        (fun H => (planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 3)) :=
      fun H₁ h1 H₂ h2 hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (h51_3 H₁ (Finset.mem_filter.mp h1).1 H₂ (Finset.mem_filter.mp h2).1 hne).2.2.2.2
    conv_lhs => rw [← hun]
    rw [Finset.card_union_of_disjoint hdisj, hPT2_p3, Finset.card_biUnion hpw3]
    push_cast; rfl
  have hu4_split : ((u4Set M).card : ℤ) =
      (((u4Set M) \ L2_sp).card : ℤ) +
      ∑ H ∈ t2Ge4Set M, (if M.cl Hᶜ ∈ u4Set M then (1 : ℤ) else 0) := by
    have hun : ((u4Set M) \ L2_sp) ∪ (u4Set M ∩ L2_sp) = u4Set M := Finset.sdiff_union_inter _ _
    have hdisj : Disjoint ((u4Set M) \ L2_sp) (u4Set M ∩ L2_sp) := Finset.disjoint_sdiff_inter _ _
    have hinter_eq : ((u4Set M ∩ L2_sp).card : ℤ) =
        ∑ H ∈ t2Ge4Set M, (if M.cl Hᶜ ∈ u4Set M then (1 : ℤ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have himg : u4Set M ∩ L2_sp =
          ((t2Ge4Set M).filter (fun H => M.cl Hᶜ ∈ u4Set M)).image (fun H => M.cl Hᶜ) := by
        ext L; simp only [Finset.mem_inter, L2_sp, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hu4, ⟨H, hH, rfl⟩⟩; exact ⟨H, ⟨hH, hu4⟩, rfl⟩
        · rintro ⟨H, ⟨hH, hu4⟩, rfl⟩; exact ⟨hu4, ⟨H, hH, rfl⟩⟩
      rw [himg, Finset.card_image_of_injOn (hinj_T2.mono (Finset.filter_subset _ _))]
    conv_lhs => rw [← hun]
    rw [Finset.card_union_of_disjoint hdisj]; push_cast; rw [hinter_eq]
  -- 6. Combine ALL pieces into `four_margin_le_disc`!
  have hT2_combine :
      ∑ H ∈ t2Ge4Set M, fourDelta M H =
      (∑ H ∈ t2Ge4Set M,
        (((hypsAbove M (M.cl Hᶜ)).card : ℤ) * (((hypsAbove M (M.cl Hᶜ)).card : ℤ) - 5) +
         2 * (((planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 2)).card : ℤ))) -
      2 * (∑ H ∈ t2Ge4Set M, (((planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 3)).card : ℤ)) +
      2 * (∑ H ∈ t2Ge4Set M, (if M.cl Hᶜ ∈ u4Set M then (1 : ℤ) else 0)) -
      (∑ H ∈ t2Ge4Set M, ((g2Deg M H : ℤ) - 3)) := by
    unfold fourDelta
    simp only [d4]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => by split_ifs <;> ring
  have hT2_sum_eq :
      (∑ H ∈ t2Ge4Set M, ∑ P ∈ (planesAbove M (M.cl Hᶜ)).filter (fun P => 3 ≤ d4 P),
        (2 * (Nat.choose (d4 P) 2 : ℤ) - 4)) +
      (∑ H ∈ t2Ge4Set M, (2 * (lineHypPairs M (M.cl Hᶜ) : ℤ) -
        4 * (((hypsAbove M (M.cl Hᶜ)).card : ℤ) - ((planesAbove M (M.cl Hᶜ)).card : ℤ)))) =
      ∑ H ∈ t2Ge4Set M,
        (((hypsAbove M (M.cl Hᶜ)).card : ℤ) * (((hypsAbove M (M.cl Hᶜ)).card : ℤ) - 5) +
         2 * (((planesAbove M (M.cl Hᶜ)).filter (fun P => d4 P = 2)).card : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hT2_local_eq
  have hT3_combine :
      ∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) ^ 2 - 2 * (g2Deg M H : ℤ) - 1) =
      (∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) ^ 2 - (g2Deg M H : ℤ) - 4)) -
      (∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) - 3)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => by ring
  linarith only [hmaster, hhand_z, hEge3_split, hL2_split, hPT3_lb, hT2_sum_eq, hPrem_lb, hL2rem_lb,
    hp41, hp3_split, hu4_split, hT2_combine, hT3_combine]

end Sec53Setup

end ZmRank5RealRoots
