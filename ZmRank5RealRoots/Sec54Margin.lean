module

public import ZmRank5RealRoots.Sec53Setup

/-!
# Sections 5.3–5.4: Lemma 5.2 and Final Margin Accounting (`1 ≤ Δ₅(M)`)

Proves:
1. **Lemma 5.2(1) (`rank3_small_lines_classify` & `lemma52_part1`):** Unconditional lower
   bounds on `fourDelta M H` for every `H ∈ 𝒯₂^{≥4}(M)`, via exhaustive max-line-size
   classification of simple rank-3 matroids with `W₂(N) ∈ {4, 5, 6}`.
2. **Lemma 5.2(2) (`lemma52_part2`):** Two covering lines `A = H'/L_H`, `B = K/L_H` when
   `2 ≤ |𝒯₂(M)|`, proving `b_H = 7 → 22 ≤ fourDelta M H`, `U_{3, 4}` sharpenings, and
   the exclusive `+4` cross-hyperplane credit (`2 ≤ (credSet M H).card`) for "$5$-pt tight"
   contractions (`n_H = 5, b_H = 6`).
3. **Lemma 5.2(3) (`lemma52_part3`):** Rigidity when `|𝒯₂(M)| = 3` and some `H₁ ∈ 𝒯₂^{≥4}`
   has `L_{H₁} ∈ 𝒰₄(M)` (forcing `|L_{H₁}| ≥ 3`, and for each other `H_j ∈ 𝒯₂`, either
   "$5$-pt tight" or `8 ≤ b_{H_j}`).
4. **Section 5.4 (`simple_rank5_connected_nonTwoPlane_disc_pos`):** Combines `four_margin_le_disc`,
   Lemma 5.1 (`|𝒯₂^{≥4}| ≤ |𝒯₂| ≤ 3`), and Lemma 5.2(1)–(3) to obtain `1 ≤ Δ₅(M)` for every
   connected, non-two-plane simple rank-5 matroid `M`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section Sec54Margin

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma finset_union_decomp {γ : Type*} [DecidableEq γ] (A B : Finset γ) :
    A ∪ B = (A \ B) ∪ (B \ A) ∪ (A ∩ B) := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

private lemma finset_card_union_decomp {γ : Type*} [DecidableEq γ] (A B : Finset γ) :
    (A ∪ B).card = (A \ B).card + (B \ A).card + (A ∩ B).card := by
  have hd1 : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hd2 : Disjoint ((A \ B) ∪ (B \ A)) (A ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_union.mp h1 with h | h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h2).2
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h2).1
  rw [finset_union_decomp A B, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-! ### 1. Lemma 5.2(1): Exhaustive Classification of Simple Rank-3 Matroids with `W₂ ≤ 6` -/

/-- Exact degree distribution and structure of simple rank-3 matroids with `W₂(N) ∈ {4, 5, 6}`:
1. `b = 4`: `n = 4, e₂ = 3, n₃ = 1` (`NP₄`).
2. `b = 5`: `n = 5, e₂ = 4, n₃ = 0` (`NP₅`).
3. `b = 6`: either `n = 6, e₂ = 5, n₃ = 0` (`NP₆`), or `n = 4, e₂ = 0, n₃ = 4` (`U_{3,4}`),
   or `n = 5, e₂ = 1, n₃ = 4` ("5-pt tight"). -/
private lemma rank3_small_lines_classify {β : Type*} [Fintype β] [DecidableEq β]
    (N : FinMatroid β) (hS : N.IsSimple) (hr : N.rank = 3) :
    let L2 := N.flats.filter (fun L => N.rk L = 2)
    let deg := fun p : β => (L2.filter (fun L => p ∈ L)).card
    let n := Fintype.card β
    let b := L2.card
    let e2 := (Finset.univ.filter (fun p : β => deg p = 2)).card
    let n3 := (Finset.univ.filter (fun p : β => deg p = 3)).card
    n ≤ b ∧
    (b = 4 → n = 4 ∧ e2 = 3 ∧ n3 = 1) ∧
    (b = 5 → n = 5 ∧ e2 = 4 ∧ n3 = 0) ∧
    (b = 6 → (n = 6 ∧ e2 = 5 ∧ n3 = 0) ∨ (n = 4 ∧ e2 = 0 ∧ n3 = 4) ∨ (n = 5 ∧ e2 = 1 ∧ n3 = 4)) := by
  intro L2 deg n b e2 n3
  have hnb : n ≤ b := by
    have h := N.rank3_points_le_lines (N.isFlat_empty_of_isSimple hS) (by rw [N.rk_empty, hr])
    have h1 : (N.slice ∅ Finset.univ 1).card = n := by
      have heq : N.slice ∅ Finset.univ 1 = Finset.univ.image (fun x : β => ({x} : Finset β)) := by
        rw [← N.botFlat_eq_empty_of_isSimple hS, simple_slice_eq_filter N hS, simple_rank1_flats N hS]
      rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    have h2 : (N.slice ∅ Finset.univ 2).card = b := by
      rw [← N.botFlat_eq_empty_of_isSimple hS, simple_slice_eq_filter N hS]
    omega
  have hn_ge3 : 3 ≤ n := by have := N.rk_le_card Finset.univ; change N.rank ≤ n at this; omega
  -- Helper: any two distinct points determine a unique line `cl {x, y} ∈ L2`.
  have hline_pair : ∀ {x y : β}, x ≠ y → N.cl ({x, y} : Finset β) ∈ L2 := fun hxy =>
    Finset.mem_filter.mpr ⟨(N.mem_flats_iff).mpr (N.isFlat_cl _),
      by rw [N.rk_cl, simple_rk_pair N hS hxy]⟩
  have hline_uniq : ∀ {L : Finset β}, L ∈ L2 → ∀ {x y : β}, x ≠ y → x ∈ L → y ∈ L →
      N.cl ({x, y} : Finset β) = L := by
    intro L hL x y hxy hxL hyL
    have hl := Finset.mem_filter.mp hL
    exact N.eq_of_subset_of_rk_eq (N.isFlat_cl _)
      (N.cl_subset_of_isFlat ((N.mem_flats_iff).mp hl.1) (Finset.insert_subset hxL (Finset.singleton_subset_iff.mpr hyL)))
      (by rw [N.rk_cl, simple_rk_pair N hS hxy, hl.2])
  -- Helper: for any line `L₀ ∈ L2` and `p ∈ L₀`, lines in `L2` through `p` other than `L₀`
  -- are disjoint on `L₀ᶜ` and cover `L₀ᶜ`!
  have hstar_partition : ∀ L₀ ∈ L2,
      (∀ p ∈ L₀, (L₀ᶜ).card ≤ (L2.filter (fun L => p ∈ L ∧ L ≠ L₀)).card *
        (Finset.univ.sup (fun L : Finset β => if L ∈ L2 then L.card else 0) - 1)) ∧
      (1 + ∑ p ∈ L₀, (L2.filter (fun L => p ∈ L ∧ L ≠ L₀)).card ≤ b) := by
    intro L₀ hL₀
    have hl0 := Finset.mem_filter.mp hL₀
    let Kmax := Finset.univ.sup (fun L : Finset β => if L ∈ L2 then L.card else 0)
    constructor
    · intro p hpL₀
      let S := L2.filter (fun L => p ∈ L ∧ L ≠ L₀)
      have hcov : L₀ᶜ ⊆ S.biUnion (fun L => L.erase p) := by
        intro q hq
        have hqnot : q ∉ L₀ := Finset.mem_compl.mp hq
        have hqp : q ≠ p := fun h => hqnot (h ▸ hpL₀)
        refine Finset.mem_biUnion.mpr ⟨N.cl ({p, q} : Finset β), ?_,
          Finset.mem_erase.mpr ⟨hqp, N.subset_cl _ (by simp)⟩⟩
        refine Finset.mem_filter.mpr ⟨hline_pair hqp.symm, N.subset_cl _ (by simp), fun heq => ?_⟩
        exact hqnot (heq ▸ N.subset_cl _ (by simp))
      have hcard_le : (L₀ᶜ).card ≤ ∑ L ∈ S, (L.erase p).card :=
        le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      have hterm_le : ∀ L ∈ S, (L.erase p).card ≤ Kmax - 1 := by
        intro L hL
        have hm := Finset.mem_filter.mp hL
        have hle_sup : L.card ≤ Kmax := by
          have := Finset.le_sup (f := fun K : Finset β => if K ∈ L2 then K.card else 0) (Finset.mem_univ L)
          simpa [hm.1] using this
        rw [Finset.card_erase_of_mem hm.2.1]; omega
      calc (L₀ᶜ).card ≤ ∑ L ∈ S, (L.erase p).card := hcard_le
        _ ≤ ∑ _L ∈ S, (Kmax - 1) := Finset.sum_le_sum hterm_le
        _ = S.card * (Kmax - 1) := by simp
    · have hpw : Set.PairwiseDisjoint (L₀ : Set β) (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ L₀)) := by
        intro p₁ hp1 p₂ hp2 hne
        refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
        have hm1 := Finset.mem_filter.mp h1; have hm2 := Finset.mem_filter.mp h2
        have h1eq := hline_uniq hL₀ hne hp1 hp2
        have h2eq := hline_uniq hm1.1 hne hm1.2.1 hm2.2.1
        exact hm1.2.2 (h2eq.symm.trans h1eq)
      have hnot0 : L₀ ∉ L₀.biUnion (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ L₀)) := by
        intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨_, _, h⟩
        exact (Finset.mem_filter.mp h).2.2 rfl
      have hsub : insert L₀ (L₀.biUnion (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ L₀))) ⊆ L2 :=
        Finset.insert_subset hL₀ (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_biUnion hpw] at hc
      omega
  -- Helper: Near-pencil formula when `L₀ ∈ L2` has `L₀.card = n - 1` (`L₀ᶜ = {q}`).
  have hnear_pencil : ∀ L₀ ∈ L2, 4 ≤ n → L₀.card + 1 = n →
      b = n ∧ e2 = n - 1 ∧ (n = 4 → n3 = 1) ∧ (5 ≤ n → n3 = 0) := by
    intro L₀ hL₀ hn_ge4 hcard
    have hcomp1 : (L₀ᶜ).card = 1 := by rw [Finset.card_compl]; omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcomp1
    have hqnot : q ∉ L₀ := Finset.mem_compl.mp (hq_eq ▸ Finset.mem_singleton_self q)
    have hL2_eq : L2 = insert L₀ (L₀.image (fun p => ({p, q} : Finset β))) := by
      ext L
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hL
        by_cases hqL : q ∈ L
        · right
          have hLge2 : 2 ≤ L.card := by have := N.rk_le_card L; have := (Finset.mem_filter.mp hL).2; omega
          have hsub_u : L ⊆ insert q L₀ := fun x _ => by
            by_cases hx : x ∈ L₀
            · exact Finset.mem_insert_of_mem hx
            · have : x ∈ L₀ᶜ := Finset.mem_compl.mpr hx
              rw [hq_eq, Finset.mem_singleton] at this; exact this ▸ Finset.mem_insert_self q L₀
          have hne_inter : (L ∩ L₀).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hLq : L ⊆ {q} := fun x hx => by
              rcases Finset.mem_insert.mp (hsub_u hx) with rfl | hx0
              · exact Finset.mem_singleton_self x
              · exact (Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨hx, hx0⟩)).elim
            have := Finset.card_le_card hLq; simp at this; omega
          obtain ⟨p, hp⟩ := hne_inter
          have hpL := (Finset.mem_inter.mp hp).1; have hp0 := (Finset.mem_inter.mp hp).2
          refine ⟨p, hp0, ?_⟩
          apply Finset.Subset.antisymm
          · exact Finset.insert_subset hpL (Finset.singleton_subset_iff.mpr hqL)
          · intro x hx
            rcases Finset.mem_insert.mp (hsub_u hx) with rfl | hx0
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · by_cases hxp : x = p
              · exact hxp ▸ Finset.mem_insert_self p {q}
              · exfalso
                have h1 := hline_uniq hL hxp hx hpL
                have h2 := hline_uniq hL₀ hxp hx0 hp0
                exact hqnot ((h1.symm.trans h2) ▸ hqL)
        · left
          have hsub : L ⊆ L₀ := fun x hx => by
            by_contra hx0
            have : x ∈ L₀ᶜ := Finset.mem_compl.mpr hx0
            rw [hq_eq, Finset.mem_singleton] at this; exact hqL (this ▸ hx)
          exact N.eq_of_subset_of_rk_eq ((N.mem_flats_iff).mp (Finset.mem_filter.mp hL).1) hsub
            (by rw [(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp hL₀).2])
      · rintro (rfl | ⟨p, hp0, rfl⟩)
        · exact hL₀
        · have hpq : p ≠ q := fun h => hqnot (h ▸ hp0)
          have hcl_eq : N.cl ({p, q} : Finset β) = {p, q} := by
            apply Finset.Subset.antisymm _ (N.subset_cl _)
            intro x hx
            by_cases hxq : x = q
            · simp [hxq]
            · have hx0 : x ∈ L₀ := by
                by_contra hnot
                have : x ∈ L₀ᶜ := Finset.mem_compl.mpr hnot
                rw [hq_eq, Finset.mem_singleton] at this; exact hxq this
              by_cases hxp : x = p
              · exact hxp ▸ Finset.mem_insert_self p {q}
              · exfalso
                have h1 := hline_uniq (hline_pair hpq) hxp hx (N.subset_cl _ (by simp))
                have h2 := hline_uniq hL₀ hxp hx0 hp0
                exact hqnot ((h1.symm.trans h2) ▸ N.subset_cl _ (by simp))
          rw [← hcl_eq]; exact hline_pair hpq
    have hnot_in : L₀ ∉ L₀.image (fun p => ({p, q} : Finset β)) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨p, _, heq⟩
      exact hqnot (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hinj : Set.InjOn (fun p => ({p, q} : Finset β)) ((L₀ : Finset β) : Set β) := fun p1 h1 p2 h2 heq => by
      dsimp only at heq
      have hp1q : p1 ≠ q := fun h => hqnot (h ▸ h1)
      have hm : p1 ∈ ({p2, q} : Finset β) := heq ▸ Finset.mem_insert_self p1 {q}
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact (hp1q (Finset.mem_singleton.mp h)).elim
    have hb_eq : b = n := by
      show L2.card = n
      rw [hL2_eq, Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injOn hinj]; omega
    have hdeg_q : deg q = L₀.card := by
      show (L2.filter (fun L => q ∈ L)).card = L₀.card
      have hf : L2.filter (fun L => q ∈ L) = L₀.image (fun p => ({p, q} : Finset β)) := by
        rw [hL2_eq]; ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨p, hp, rfl⟩, hqL⟩
          · exact (hqnot hqL).elim
          · exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨Or.inr ⟨p, hp, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩
      rw [hf, Finset.card_image_of_injOn hinj]
    have hdeg_p : ∀ p ∈ L₀, deg p = 2 := by
      intro p hp0
      show (L2.filter (fun L => p ∈ L)).card = 2
      have hf : L2.filter (fun L => p ∈ L) = {L₀, ({p, q} : Finset β)} := by
        rw [hL2_eq]; ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨p', hp', rfl⟩, hpL⟩
          · exact Or.inl rfl
          · right
            rcases Finset.mem_insert.mp hpL with rfl | hq'
            · rfl
            · exact (hqnot ((Finset.mem_singleton.mp hq') ▸ hp0)).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hp0⟩
          · exact ⟨Or.inr ⟨p, hp0, rfl⟩, Finset.mem_insert_self p {q}⟩
      have hne : L₀ ≠ ({p, q} : Finset β) := fun h => hqnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      rw [hf, Finset.card_pair hne]
    have he2_eq : e2 = n - 1 := by
      show (Finset.univ.filter (fun p : β => deg p = 2)).card = n - 1
      have hq3 : deg q ≠ 2 := by omega
      have hset : Finset.univ.filter (fun p : β => deg p = 2) = L₀ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hd2
          by_contra hpnot
          have : p ∈ L₀ᶜ := Finset.mem_compl.mpr hpnot
          rw [hq_eq, Finset.mem_singleton] at this; subst this; exact hq3 hd2
        · exact hdeg_p p
      rw [hset]; omega
    refine ⟨hb_eq, he2_eq, fun hn4 => ?_, fun hn5 => ?_⟩
    · show (Finset.univ.filter (fun p : β => deg p = 3)).card = 1
      have hset : Finset.univ.filter (fun p : β => deg p = 3) = {q} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hd3
          by_contra hne
          have hp0 : p ∈ L₀ := by
            by_contra hnot
            have : p ∈ L₀ᶜ := Finset.mem_compl.mpr hnot
            rw [hq_eq, Finset.mem_singleton] at this; exact hne this
          have := hdeg_p p hp0; omega
        · rintro rfl; omega
      rw [hset, Finset.card_singleton]
    · show (Finset.univ.filter (fun p : β => deg p = 3)).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      by_cases hp0 : p ∈ L₀
      · have := hdeg_p p hp0; omega
      · have : p ∈ L₀ᶜ := Finset.mem_compl.mpr hp0
        rw [hq_eq, Finset.mem_singleton] at this; subst this; omega
  -- Helper: Uniform `U_{3, n}` (`Kmax = 2`) has `b = C(n, 2)` and every point has `deg = n - 1`.
  have hunif : (∀ L ∈ L2, L.card ≤ 2) →
      b = Nat.choose n 2 ∧ (∀ p : β, deg p = n - 1) := by
    intro hle2
    have hL2_eq : L2 = (Finset.univ : Finset β).powersetCard 2 := by
      ext L
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · intro hL
        have h1 := hle2 L hL
        have h2 : 2 ≤ L.card := by have := N.rk_le_card L; have := (Finset.mem_filter.mp hL).2; omega
        omega
      · intro hc2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
        have hcl := hline_pair hxy
        have hsub : ({x, y} : Finset β) ⊆ N.cl ({x, y} : Finset β) := N.subset_cl _
        have hle := hle2 _ hcl
        have hge := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at hge
        have heq : ({x, y} : Finset β) = N.cl ({x, y} : Finset β) := Finset.eq_of_subset_of_card_le hsub (by omega)
        rwa [heq]
    have hb_eq : b = Nat.choose n 2 := by
      show L2.card = Nat.choose n 2
      rw [hL2_eq, Finset.card_powersetCard, Finset.card_univ]
    refine ⟨hb_eq, fun p => ?_⟩
    show (L2.filter (fun L => p ∈ L)).card = n - 1
    have hf : L2.filter (fun L => p ∈ L) = (Finset.univ.erase p).image (fun q => ({p, q} : Finset β)) := by
      rw [hL2_eq]; ext L; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hc2, hpL⟩
        have hc1 : (L.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpL]; omega
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
        have hqL : q ∈ L.erase p := hq ▸ Finset.mem_singleton_self q
        exact ⟨q, ⟨(Finset.mem_erase.mp hqL).1, Finset.mem_univ q⟩, by rw [← Finset.insert_erase hpL, hq]⟩
      · rintro ⟨q, ⟨hqp, _⟩, rfl⟩
        exact ⟨Finset.card_pair hqp.symm, Finset.mem_insert_self p {q}⟩
    have hinj : Set.InjOn (fun q => ({p, q} : Finset β)) ((Finset.univ.erase p : Finset β) : Set β) :=
        fun q1 h1 q2 h2 heq => by
      dsimp only at heq
      have hm : q1 ∈ ({p, q2} : Finset β) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q1)
      rcases Finset.mem_insert.mp hm with h | h
      · exact ((Finset.mem_erase.mp h1).1 h).elim
      · exact Finset.mem_singleton.mp h
    rw [hf, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
  -- Pick a line `L* ∈ L2` achieving the maximum size `k := Kmax` (`2 ≤ k < n`).
  have hL2_ne : L2.Nonempty := by
    have : 0 < b := by omega
    exact Finset.card_pos.mp this
  obtain ⟨Lstar, hLstar_mem, hLstar_max⟩ := Finset.exists_max_image L2 Finset.card hL2_ne
  set k := Lstar.card
  have hk_ge2 : 2 ≤ k := by have := N.rk_le_card Lstar; have := (Finset.mem_filter.mp hLstar_mem).2; omega
  have hk_lt_n : k < n := by
    by_contra hge
    have hEq : Lstar = Finset.univ := Finset.eq_univ_of_card Lstar (by have := Finset.card_le_univ Lstar; omega)
    have := (Finset.mem_filter.mp hLstar_mem).2; rw [hEq] at this; change N.rank = 2 at this; omega
  have hsup_eq : Finset.univ.sup (fun L : Finset β => if L ∈ L2 then L.card else 0) = k := by
    apply le_antisymm
    · refine Finset.sup_le fun L _ => ?_
      split_ifs with hL
      · exact hLstar_max L hL
      · exact Nat.zero_le _
    · have := Finset.le_sup (f := fun L : Finset β => if L ∈ L2 then L.card else 0) (Finset.mem_univ Lstar)
      simpa [hLstar_mem] using this
  -- Helper for `r = 2` (`Lstarᶜ = {r₁, r₂}`): counts lines and gives exact `5`-pt tight when `k = 3, b = 6`!
  have hr2_case : k + 2 = n →
      (b = 2 * k ∧ (k = 3 → e2 = 1 ∧ n3 = 4)) ∨ 2 * k + 2 ≤ b := by
    intro hkn
    have hcomp2 : (Lstarᶜ).card = 2 := by rw [Finset.card_compl]; omega
    obtain ⟨r₁, r₂, hr12, hreq⟩ := Finset.card_eq_two.mp hcomp2
    have hr1not : r₁ ∉ Lstar := Finset.mem_compl.mp (hreq ▸ Finset.mem_insert_self r₁ {r₂})
    have hr2not : r₂ ∉ Lstar := Finset.mem_compl.mp (hreq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
    let B := N.cl ({r₁, r₂} : Finset β)
    have hB_mem : B ∈ L2 := hline_pair hr12
    have hB_ne : B ≠ Lstar := fun h => hr1not (h ▸ N.subset_cl _ (by simp))
    -- At most 1 point of `Lstar` lies in `B`!
    have hBL_le1 : (B ∩ Lstar).card ≤ 1 := by
      by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (B ∩ Lstar).card)
      have h1 := hline_uniq hB_mem hxy (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
      have h2 := hline_uniq hLstar_mem hxy (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      exact hB_ne (h1.symm.trans h2)
    -- Every `p ∈ Lstar \ B` has `m(p) ≥ 2` (namely `cl {p, r₁} ≠ cl {p, r₂}`, both distinct from `B` and `Lstar`)!
    have hm_ge2 : ∀ p ∈ Lstar, p ∉ B → 2 ≤ (L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)).card := by
      intro p hpL hpnotB
      have hpr1 : p ≠ r₁ := fun h => hr1not (h ▸ hpL)
      have hpr2 : p ≠ r₂ := fun h => hr2not (h ▸ hpL)
      let K₁ := N.cl ({p, r₁} : Finset β)
      let K₂ := N.cl ({p, r₂} : Finset β)
      have hK12 : K₁ ≠ K₂ := fun heq => by
        have hr2in : r₂ ∈ K₁ := heq ▸ N.subset_cl _ (by simp)
        have hBeq := hline_uniq (hline_pair hpr1) hr12 (N.subset_cl _ (by simp)) hr2in
        exact hpnotB (show p ∈ B from by dsimp only [B]; rw [hBeq]; exact N.subset_cl _ (by simp))
      have hsub : ({K₁, K₂} : Finset (Finset β)) ⊆ L2.filter (fun L => p ∈ L ∧ L ≠ Lstar) := by
        intro L hL
        rcases Finset.mem_insert.mp hL with rfl | hL
        · exact Finset.mem_filter.mpr ⟨hline_pair hpr1, N.subset_cl _ (by simp),
            fun h => hr1not (h ▸ N.subset_cl _ (by simp))⟩
        · rw [Finset.mem_singleton.mp hL]
          exact Finset.mem_filter.mpr ⟨hline_pair hpr2, N.subset_cl _ (by simp),
            fun h => hr2not (h ▸ N.subset_cl _ (by simp))⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hK12] at this
    by_cases hBL0 : (B ∩ Lstar).card = 0
    · right
      have hB_disj : ∀ p ∈ Lstar, p ∉ B := fun p hpL hpB => by
        have := Finset.card_eq_zero.mp hBL0
        exact Finset.notMem_empty p (this ▸ Finset.mem_inter.mpr ⟨hpB, hpL⟩)
      -- `B` is NOT in any `L2.filter (p ∈ L ∧ L ≠ Lstar)` for `p ∈ Lstar`!
      have hpw : Set.PairwiseDisjoint (Lstar : Set β) (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)) := by
        intro p₁ hp1 p₂ hp2 hne
        refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
        have hm1 := Finset.mem_filter.mp h1; have hm2 := Finset.mem_filter.mp h2
        exact hm1.2.2 ((hline_uniq hm1.1 hne hm1.2.1 hm2.2.1).symm.trans (hline_uniq hLstar_mem hne hp1 hp2))
      have hBnot_bi : B ∉ Lstar.biUnion (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)) := fun hm => by
        rcases Finset.mem_biUnion.mp hm with ⟨p, hpL, hB'⟩
        exact hB_disj p hpL (Finset.mem_filter.mp hB').2.1
      have hLnot_bi : Lstar ∉ Lstar.biUnion (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)) := fun hm => by
        rcases Finset.mem_biUnion.mp hm with ⟨_, _, h'⟩; exact (Finset.mem_filter.mp h').2.2 rfl
      have hsub : insert Lstar (insert B (Lstar.biUnion (fun p => L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)))) ⊆ L2 :=
        Finset.insert_subset hLstar_mem (Finset.insert_subset hB_mem
          (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hB_ne.symm, hLnot_bi]),
        Finset.card_insert_of_notMem hBnot_bi, Finset.card_biUnion hpw] at hc
      have hsum_ge : 2 * k ≤ ∑ p ∈ Lstar, (L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)).card := by
        calc 2 * k = ∑ _p ∈ Lstar, 2 := by simp [mul_comm, k]
          _ ≤ ∑ p ∈ Lstar, (L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)).card :=
              Finset.sum_le_sum fun p hp => hm_ge2 p hp (hB_disj p hp)
      omega
    · left
      have hBL1 : (B ∩ Lstar).card = 1 := by omega
      obtain ⟨o, ho_eq⟩ := Finset.card_eq_one.mp hBL1
      have hoB : o ∈ B := (Finset.mem_inter.mp (ho_eq ▸ Finset.mem_singleton_self o)).1
      have hoL : o ∈ Lstar := (Finset.mem_inter.mp (ho_eq ▸ Finset.mem_singleton_self o)).2
      have hB_eq : B = {o, r₁, r₂} := by
        apply Finset.Subset.antisymm
        · intro x hx
          by_cases hxL : x ∈ Lstar
          · have : x ∈ B ∩ Lstar := Finset.mem_inter.mpr ⟨hx, hxL⟩
            rw [ho_eq, Finset.mem_singleton] at this; rw [this]; exact Finset.mem_insert_self o _
          · have : x ∈ Lstarᶜ := Finset.mem_compl.mpr hxL
            rw [hreq] at this; exact Finset.mem_insert_of_mem this
        · exact Finset.insert_subset hoB (Finset.insert_subset (N.subset_cl _ (by simp))
            (Finset.singleton_subset_iff.mpr (N.subset_cl _ (by simp))))
      -- Classify ALL lines of `L2`: `Lstar`, `B`, and `{a, r_j}` (`a ∈ Lstar.erase o, j ∈ {1, 2}`)!
      have hL2_eq : L2 = insert Lstar (insert B
          (((Lstar.erase o) ×ˢ ({r₁, r₂} : Finset β)).image (fun q => ({q.1, q.2} : Finset β)))) := by
        ext L
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · intro hL
          by_cases hLL : L = Lstar
          · exact Or.inl hLL
          by_cases hLB : L = B
          · exact Or.inr (Or.inl hLB)
          right; right
          have hLge2 : 2 ≤ L.card := by have := N.rk_le_card L; have := (Finset.mem_filter.mp hL).2; omega
          have hnot_sub_L : ¬ (L ⊆ Lstar) := fun hs => hLL (N.eq_of_subset_of_rk_eq
            ((N.mem_flats_iff).mp (Finset.mem_filter.mp hL).1) hs
            (by rw [(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp hLstar_mem).2]))
          obtain ⟨r, hrL, hrnotL⟩ := Finset.not_subset.mp hnot_sub_L
          have hrin : r = r₁ ∨ r = r₂ := by
            have : r ∈ Lstarᶜ := Finset.mem_compl.mpr hrnotL
            rw [hreq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          have hnot_sub_B : ¬ (L ⊆ B) := fun hs => hLB (N.eq_of_subset_of_rk_eq
            ((N.mem_flats_iff).mp (Finset.mem_filter.mp hL).1) hs
            (by rw [(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp hB_mem).2]))
          obtain ⟨a, haL, hanotB⟩ := Finset.not_subset.mp hnot_sub_B
          have ha_Lstar : a ∈ Lstar := by
            by_contra hnot
            have : a ∈ Lstarᶜ := Finset.mem_compl.mpr hnot
            rw [hreq, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> exact hanotB (N.subset_cl _ (by simp))
          have hao : a ≠ o := fun h => hanotB (h ▸ hoB)
          refine ⟨(a, r), ⟨⟨hao, ha_Lstar⟩, hrin⟩, ?_⟩
          apply Finset.Subset.antisymm
          · exact Finset.insert_subset haL (Finset.singleton_subset_iff.mpr hrL)
          · intro x hx
            by_cases hxL : x ∈ Lstar
            · by_cases hxa : x = a
              · exact hxa ▸ Finset.mem_insert_self a {r}
              · exfalso
                exact hLL ((hline_uniq hL hxa hx haL).symm.trans (hline_uniq hLstar_mem hxa hxL ha_Lstar))
            · have hxin : x = r₁ ∨ x = r₂ := by
                have : x ∈ Lstarᶜ := Finset.mem_compl.mpr hxL
                rw [hreq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
              by_cases hxr : x = r
              · simp [hxr]
              · exfalso
                have hrB : r ∈ B := by rcases hrin with rfl | rfl <;> exact N.subset_cl _ (by simp)
                have hxB : x ∈ B := by rcases hxin with rfl | rfl <;> exact N.subset_cl _ (by simp)
                exact hLB ((hline_uniq hL hxr hx hrL).symm.trans (hline_uniq hB_mem hxr hxB hrB))
        · rintro (rfl | rfl | ⟨⟨a, r⟩, ⟨⟨hao, haL⟩, hrin⟩, rfl⟩)
          · exact hLstar_mem
          · exact hB_mem
          · have hrnot : r ∉ Lstar := by rcases hrin with rfl | rfl <;> assumption
            have har : a ≠ r := fun h => hrnot (h ▸ haL)
            have hanotB : a ∉ B := fun haB => hao (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨haB, haL⟩))
            have hcl_eq : N.cl ({a, r} : Finset β) = {a, r} := by
              apply Finset.Subset.antisymm _ (N.subset_cl _)
              intro x hx
              by_cases hxL : x ∈ Lstar
              · by_cases hxa : x = a
                · exact hxa ▸ Finset.mem_insert_self a {r}
                · exfalso
                  have h1 := hline_uniq (hline_pair har) hxa hx (N.subset_cl _ (by simp))
                  have h2 := hline_uniq hLstar_mem hxa hxL haL
                  exact hrnot ((h1.symm.trans h2) ▸ N.subset_cl _ (by simp))
              · have hxin : x = r₁ ∨ x = r₂ := by
                  have : x ∈ Lstarᶜ := Finset.mem_compl.mpr hxL
                  rw [hreq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
                by_cases hxr : x = r
                · simp [hxr]
                · exfalso
                  have hrB : r ∈ B := by rcases hrin with rfl | rfl <;> exact N.subset_cl _ (by simp)
                  have hxB : x ∈ B := by rcases hxin with rfl | rfl <;> exact N.subset_cl _ (by simp)
                  have h1 := hline_uniq (hline_pair har) hxr hx (N.subset_cl _ (by simp))
                  have h2 := hline_uniq hB_mem hxr hxB hrB
                  exact hanotB ((h1.symm.trans h2) ▸ N.subset_cl _ (by simp))
            rw [← hcl_eq]; exact hline_pair har
      have hinj : Set.InjOn (fun q : β × β => ({q.1, q.2} : Finset β))
          ((((Lstar.erase o) ×ˢ ({r₁, r₂} : Finset β) : Finset (β × β)) : Set (β × β))) := by
        intro ⟨a1, x1⟩ h1 ⟨a2, x2⟩ h2 heq
        have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
        dsimp only at hm1 hm2 heq
        have ha1 := (Finset.mem_erase.mp hm1.1).2; have ha2 := (Finset.mem_erase.mp hm2.1).2
        have hx1not : x1 ∉ Lstar := by
          rcases Finset.mem_insert.mp hm1.2 with rfl | h
          · exact hr1not
          · rw [Finset.mem_singleton.mp h]; exact hr2not
        have hx2not : x2 ∉ Lstar := by
          rcases Finset.mem_insert.mp hm2.2 with rfl | h
          · exact hr1not
          · rw [Finset.mem_singleton.mp h]; exact hr2not
        have ha_eq : a1 = a2 := by
          have hm : a1 ∈ ({a2, x2} : Finset β) := heq ▸ Finset.mem_insert_self a1 {x1}
          rcases Finset.mem_insert.mp hm with h | h
          · exact h
          · exact (hx2not ((Finset.mem_singleton.mp h) ▸ ha1)).elim
        have hx_eq : x1 = x2 := by
          have hm : x1 ∈ ({a2, x2} : Finset β) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x1)
          rcases Finset.mem_insert.mp hm with h | h
          · exact (hx1not (h ▸ ha2)).elim
          · exact Finset.mem_singleton.mp h
        exact Prod.ext ha_eq hx_eq
      have hBnot_img : B ∉ ((Lstar.erase o) ×ˢ ({r₁, r₂} : Finset β)).image (fun q => ({q.1, q.2} : Finset β)) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨⟨a, x⟩, hp, heq⟩
        have hp' := Finset.mem_product.mp hp
        dsimp only at hp' heq
        have ha := Finset.mem_erase.mp hp'.1
        have haB : a ∈ B := heq ▸ Finset.mem_insert_self a {x}
        exact ha.1 (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨haB, ha.2⟩))
      have hLnot_img : Lstar ∉ ((Lstar.erase o) ×ˢ ({r₁, r₂} : Finset β)).image (fun q => ({q.1, q.2} : Finset β)) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨⟨a, x⟩, hp, heq⟩
        have hp' := Finset.mem_product.mp hp
        dsimp only at hp' heq
        have hx := hp'.2
        have hxL : x ∈ Lstar := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr1not hxL
        · rw [Finset.mem_singleton.mp hx] at hxL; exact hr2not hxL
      have hb_eq : b = 2 * k := by
        show L2.card = 2 * k
        rw [hL2_eq, Finset.card_insert_of_notMem (by simp [hB_ne.symm, hLnot_img]),
          Finset.card_insert_of_notMem hBnot_img, Finset.card_image_of_injOn hinj,
          Finset.card_product, Finset.card_erase_of_mem hoL, Finset.card_pair hr12]
        omega
      refine ⟨hb_eq, fun hk3 => ?_⟩
      -- When `k = 3`: `deg(o) = 2`, and `deg(x) = 3` for all `x ≠ o`!
      have hdeg_o : deg o = 2 := by
        show (L2.filter (fun L => o ∈ L)).card = 2
        have hf : L2.filter (fun L => o ∈ L) = {Lstar, B} := by
          rw [hL2_eq]; ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
            Finset.mem_product, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | ⟨⟨a, x⟩, ⟨⟨hao, _⟩, hxin⟩, rfl⟩, hoIn⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso
              dsimp only at hoIn hxin
              rcases Finset.mem_insert.mp hoIn with h | h
              · exact hao h.symm
              · rw [← Finset.mem_singleton.mp h] at hxin
                rcases hxin with h1 | h2
                · exact hr1not (h1 ▸ hoL)
                · exact hr2not (h2 ▸ hoL)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hoL⟩
            · exact ⟨Or.inr (Or.inl rfl), hoB⟩
        rw [hf, Finset.card_pair hB_ne.symm]
      have hdeg_ne_o : ∀ x : β, x ≠ o → deg x = 3 := by
        intro x hxo
        show (L2.filter (fun L => x ∈ L)).card = 3
        by_cases hxL : x ∈ Lstar
        · have hx_er : x ∈ Lstar.erase o := Finset.mem_erase.mpr ⟨hxo, hxL⟩
          have hxnotB : x ∉ B := fun hxB => hxo (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨hxB, hxL⟩))
          have hf : L2.filter (fun L => x ∈ L) = {Lstar, {x, r₁}, {x, r₂}} := by
            rw [hL2_eq]; ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
              Finset.mem_product, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | ⟨⟨a, y⟩, ⟨⟨hao, haL⟩, hyin⟩, rfl⟩, hxIn⟩
              · exact Or.inl rfl
              · exact (hxnotB hxIn).elim
              · dsimp only at hxIn hyin
                rcases Finset.mem_insert.mp hxIn with hxa | hxy
                · subst hxa
                  rcases hyin with rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · exfalso
                  rw [← Finset.mem_singleton.mp hxy] at hyin
                  rcases hyin with rfl | rfl <;> contradiction
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, hxL⟩
              · exact ⟨Or.inr (Or.inr ⟨(x, r₁), ⟨⟨hxo, hxL⟩, Or.inl rfl⟩, rfl⟩), Finset.mem_insert_self x _⟩
              · exact ⟨Or.inr (Or.inr ⟨(x, r₂), ⟨⟨hxo, hxL⟩, Or.inr rfl⟩, rfl⟩), Finset.mem_insert_self x _⟩
          have hne1 : Lstar ≠ ({x, r₁} : Finset β) := fun h => hr1not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁))
          have hne2 : Lstar ≠ ({x, r₂} : Finset β) := fun h => hr2not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
          have hne12 : ({x, r₁} : Finset β) ≠ {x, r₂} := fun h => by
            have hm : r₁ ∈ ({x, r₂} : Finset β) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁)
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hr1not (h1 ▸ hxL)
            · exact hr12 (Finset.mem_singleton.mp h2)
          rw [hf, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12]
        · have hxin : x = r₁ ∨ x = r₂ := by
            have : x ∈ Lstarᶜ := Finset.mem_compl.mpr hxL
            rw [hreq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          have hxB : x ∈ B := by rcases hxin with rfl | rfl <;> exact N.subset_cl _ (by simp)
          have hf : L2.filter (fun L => x ∈ L) = insert B ((Lstar.erase o).image (fun a => ({a, x} : Finset β))) := by
            rw [hL2_eq]; ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
              Finset.mem_product, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | ⟨⟨a, y⟩, ⟨⟨hao, haL⟩, hyin⟩, rfl⟩, hxIn⟩
              · exact (hxL hxIn).elim
              · exact Or.inl rfl
              · right
                dsimp only at hxIn
                rcases Finset.mem_insert.mp hxIn with hxa | hxy
                · exact (hxL (hxa ▸ haL)).elim
                · exact ⟨a, ⟨hao, haL⟩, by rw [Finset.mem_singleton.mp hxy]⟩
            · rintro (rfl | ⟨a, ⟨hao, haL⟩, rfl⟩)
              · exact ⟨Or.inr (Or.inl rfl), hxB⟩
              · exact ⟨Or.inr (Or.inr ⟨(a, x), ⟨⟨hao, haL⟩, hxin⟩, rfl⟩),
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩
          have hBnot : B ∉ (Lstar.erase o).image (fun a => ({a, x} : Finset β)) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
            have haB : a ∈ B := heq ▸ Finset.mem_insert_self a {x}
            exact (Finset.mem_erase.mp ha).1 (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨haB, (Finset.mem_erase.mp ha).2⟩))
          have hinjx : Set.InjOn (fun a => ({a, x} : Finset β)) ((Lstar.erase o : Finset β) : Set β) :=
              fun a1 h1 a2 h2 heq => by
            dsimp only at heq
            have hm : a1 ∈ ({a2, x} : Finset β) := heq ▸ Finset.mem_insert_self a1 {x}
            rcases Finset.mem_insert.mp hm with h | h
            · exact h
            · exact (hxL ((Finset.mem_singleton.mp h) ▸ (Finset.mem_erase.mp h1).2)).elim
          rw [hf, Finset.card_insert_of_notMem hBnot, Finset.card_image_of_injOn hinjx, Finset.card_erase_of_mem hoL]
          omega
      have he2_eq : e2 = 1 := by
        show (Finset.univ.filter (fun p : β => deg p = 2)).card = 1
        have hset : Finset.univ.filter (fun p : β => deg p = 2) = {o} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h2; by_contra hne; have := hdeg_ne_o x hne; omega
          · rintro rfl; exact hdeg_o
        rw [hset, Finset.card_singleton]
      have hn3_eq : n3 = 4 := by
        show (Finset.univ.filter (fun p : β => deg p = 3)).card = 4
        have hset : Finset.univ.filter (fun p : β => deg p = 3) = Finset.univ.erase o := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro h3 hEq; subst hEq; omega
          · exact hdeg_ne_o x
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]; omega
      exact ⟨he2_eq, hn3_eq⟩
  -- Now finish all three branches `b = 4`, `b = 5`, `b = 6` cleanly!
  refine ⟨hnb, ?_, ?_, ?_⟩
  · intro hb4
    have hn_le4 : n ≤ 4 := by omega
    have hcases : n = 3 ∨ n = 4 := by omega
    rcases hcases with hn3' | hn4
    · exfalso
      have hk2 : k = 2 := by omega
      have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
      have hb := hu.1; rw [hn3'] at hb; norm_num at hb; omega
    · have hk_cases : k = 2 ∨ k = 3 := by omega
      rcases hk_cases with hk2 | hk3
      · exfalso
        have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
        have hb := hu.1; rw [hn4, show Nat.choose 4 2 = 6 by decide] at hb; omega
      · obtain ⟨_, he2, hn3_4, _⟩ := hnear_pencil Lstar hLstar_mem (by omega) (by omega)
        exact ⟨hn4, by omega, hn3_4 hn4⟩
  · intro hb5
    have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with hn3' | hn4 | hn5
    · exfalso
      have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
      have hb := hu.1; rw [hn3', show Nat.choose 3 2 = 3 by decide] at hb; omega
    · exfalso
      have hk_cases : k = 2 ∨ k = 3 := by omega
      rcases hk_cases with hk2 | hk3
      · have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
        have hb := hu.1; rw [hn4, show Nat.choose 4 2 = 6 by decide] at hb; omega
      · obtain ⟨hb4, _, _, _⟩ := hnear_pencil Lstar hLstar_mem (by omega) (by omega)
        omega
    · have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with hk2 | hk3 | hk4
      · exfalso
        have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
        have hb := hu.1; rw [hn5, show Nat.choose 5 2 = 10 by decide] at hb; omega
      · exfalso
        rcases hr2_case (by omega) with ⟨hb6, _⟩ | hb8 <;> omega
      · obtain ⟨_, he2, _, hn3_5⟩ := hnear_pencil Lstar hLstar_mem (by omega) (by omega)
        exact ⟨hn5, by omega, hn3_5 (by omega)⟩
  · intro hb6
    have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with hn3' | hn4 | hn5 | hn6
    · exfalso
      have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
      have hb := hu.1; rw [hn3', show Nat.choose 3 2 = 3 by decide] at hb; omega
    · right; left
      have hk_cases : k = 2 ∨ k = 3 := by omega
      rcases hk_cases with hk2 | hk3
      · obtain ⟨_, hdeg⟩ := hunif (fun L hL => by have := hLstar_max L hL; omega)
        have he2_0 : e2 = 0 := by
          show (Finset.univ.filter (fun p : β => deg p = 2)).card = 0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _; have := hdeg p; omega
        have hn3_4 : n3 = 4 := by
          show (Finset.univ.filter (fun p : β => deg p = 3)).card = 4
          have hset : Finset.univ.filter (fun p : β => deg p = 3) = Finset.univ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := hdeg p; omega
          rw [hset, Finset.card_univ]; exact hn4
        exact ⟨hn4, he2_0, hn3_4⟩
      · exfalso
        obtain ⟨hb4, _, _, _⟩ := hnear_pencil Lstar hLstar_mem (by omega) (by omega)
        omega
    · right; right
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with hk2 | hk3 | hk4
      · exfalso
        have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
        have hb := hu.1; rw [hn5, show Nat.choose 5 2 = 10 by decide] at hb; omega
      · rcases hr2_case (by omega) with ⟨_, h5pt⟩ | hb8
        · obtain ⟨he2, hn3_⟩ := h5pt hk3
          exact ⟨hn5, he2, hn3_⟩
        · omega
      · exfalso
        obtain ⟨hb5, _, _, _⟩ := hnear_pencil Lstar hLstar_mem (by omega) (by omega)
        omega
    · left
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_cases with hk2 | hk3 | hk4 | hk5
      · exfalso
        have hu := hunif (fun L hL => by have := hLstar_max L hL; omega)
        have hb := hu.1; rw [hn6, show Nat.choose 6 2 = 15 by decide] at hb; omega
      · exfalso
        -- `n = 6, k = 3`: `r = 3`, so each of the 3 points of `Lstar` has `m(p) ≥ 2`, giving `b ≥ 7`!
        obtain ⟨hdiv, hsum⟩ := hstar_partition Lstar hLstar_mem
        rw [hsup_eq] at hdiv
        have hcomp3 : (Lstarᶜ).card = 3 := by rw [Finset.card_compl]; omega
        have hge2 : ∀ p ∈ Lstar, 2 ≤ (L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)).card := fun p hp => by
          have := hdiv p hp; rw [hcomp3, hk3] at this; omega
        have hsum_ge : 6 ≤ ∑ p ∈ Lstar, (L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)).card := by
          calc 6 = ∑ _p ∈ Lstar, 2 := by simp [hk3, k]
            _ ≤ ∑ p ∈ Lstar, (L2.filter (fun L => p ∈ L ∧ L ≠ Lstar)).card := Finset.sum_le_sum hge2
        omega
      · exfalso
        rcases hr2_case (by omega) with ⟨hb8, _⟩ | hb10 <;> omega
      · obtain ⟨_, he2, _, hn3_6⟩ := hnear_pencil Lstar hLstar_mem (by omega) (by omega)
        exact ⟨hn6, by omega, hn3_6 (by omega)⟩

/-- Transfer `e2`, `n3` between `planesAbove M L` and `N := M.contractFlat hL`! -/
private lemma contractFlat_line_deg_counts (M : FinMatroid α) (_hr : M.rank = 5)
    {L : Finset α} (hL : M.IsFlat L) (hrL : M.rk L = 2) (d : ℕ) :
    let N := M.contractFlat hL
    let L2N := N.flats.filter (fun S => N.rk S = 2)
    (Finset.univ.filter (fun P : M.CoverAtom L => (L2N.filter (fun S => P ∈ S)).card = d)).card =
      ((planesAbove M L).filter (fun P => (hypsAbove M P).card = d)).card := by
  intro N L2N
  have hdeg_eq : ∀ P : M.CoverAtom L,
      (L2N.filter (fun S => P ∈ S)).card = (hypsAbove M P.1).card := by
    intro P
    have hP_sl := (M.mem_slice_iff).mp P.2
    refine Finset.card_bij (fun S _ => M.liftCover L S) ?_ ?_ ?_
    · intro S hSmem
      have hs := Finset.mem_filter.mp hSmem
      have hs2 := Finset.mem_filter.mp hs.1
      have hSf := (N.mem_flats_iff).mp hs2.1
      have hrS : M.rk (M.liftCover L S) - 2 = 2 := by simpa [N, contractFlat_rk, hrL] using hs2.2
      have hge : 2 ≤ M.rk (M.liftCover L S) := hrL ▸ M.rk_mono (M.subset_liftCover L S)
      refine (mem_hypsAbove_iff M).mpr ⟨M.isFlat_liftCover_of_isFlat hL hSf, by omega, ?_⟩
      intro x hxP
      exact Finset.mem_union_right L (Finset.mem_biUnion.mpr ⟨P, hs.2, hxP⟩)
    · intro S₁ h1 S₂ h2 heq
      have h1f := (N.mem_flats_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have h2f := (N.mem_flats_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      rw [← M.flatToCover_liftCover_of_isFlat hL h1f, ← M.flatToCover_liftCover_of_isFlat hL h2f, heq]
    · intro H hH
      have hh := (mem_hypsAbove_iff M).mp hH
      have hLH : L ⊆ H := hP_sl.2.1.trans hh.2.2
      refine ⟨M.flatToCover L H, ?_, M.liftCover_flatToCover hL hh.1 hLH⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(N.mem_flats_iff).mpr (M.isFlat_flatToCover_of_isFlat hL hh.1 hLH),
         by simp [N, contractFlat_rk, M.liftCover_flatToCover hL hh.1 hLH, hh.2.1, hrL]⟩, ?_⟩
      simp [flatToCover, hh.2.2]
  refine Finset.card_bij (fun P _ => P.1) ?_ ?_ ?_
  · intro P hP
    have hp := (Finset.mem_filter.mp hP).2
    have hP_sl := (M.mem_slice_iff).mp P.2
    exact Finset.mem_filter.mpr ⟨(mem_planesAbove_iff M).mpr ⟨hP_sl.1, by omega, hP_sl.2.1⟩,
      by rw [← hdeg_eq P]; exact hp⟩
  · intro P₁ _ P₂ _ heq; exact Subtype.ext heq
  · intro P hP
    have hp := Finset.mem_filter.mp hP
    have hpm := (mem_planesAbove_iff M).mp hp.1
    have hP_sl : P ∈ M.slice L Finset.univ 1 := (M.mem_slice_iff).mpr
      ⟨hpm.1, hpm.2.2, Finset.subset_univ P, by omega⟩
    refine ⟨⟨P, hP_sl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [hdeg_eq ⟨P, hP_sl⟩]; exact hp.2

/-- **Lemma 5.2(1):** Exact lower bounds on `fourDelta M H` for every `H ∈ 𝒯₂^{≥4}(M)`:
- Always `-4 ≤ fourDelta M H`.
- `8 ≤ b_H → 3 ≤ fourDelta M H`.
- `b_H = 6` splits into: `n_H = 6` (`13 ≤ fourDelta M H`), `L_H ∈ u4Set M` (`fourDelta M H = 3 - d_H ≥ -3`),
  or `n_H = 5` (`fourDelta M H = 3 - d_H ≥ -3`).
- `b_H = 5 → 6 ≤ fourDelta M H`.
- `b_H = 4 → fourDelta M H = -1`. -/
lemma lemma52_part1 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    (hconn : M.IsConnected) (hntp : ¬ M.IsTwoPlaneUnion)
    {H : Finset α} (hH : H ∈ t2Ge4Set M) :
    let L := M.cl Hᶜ
    let b := (hypsAbove M L).card
    let n := (planesAbove M L).card
    g2Deg M H ≤ b ∧ 4 ≤ b ∧ -4 ≤ fourDelta M H ∧
    (8 ≤ b → 3 ≤ fourDelta M H) ∧
    (b = 6 → (n = 6 ∧ 13 ≤ fourDelta M H) ∨
      (L ∈ u4Set M ∧ fourDelta M H = 3 - (g2Deg M H : ℤ) ∧ -3 ≤ fourDelta M H) ∨
      (n = 5 ∧ fourDelta M H = 3 - (g2Deg M H : ℤ) ∧ -3 ≤ fourDelta M H)) ∧
    (b = 5 → 6 ≤ fourDelta M H) ∧
    (b = 4 → fourDelta M H = -1) := by
  intro L b n
  have hH_t2 := (Finset.mem_filter.mp hH).1
  have hH4 := (Finset.mem_filter.mp hH_t2).1
  have hd_ge4 : 4 ≤ g2Deg M H := (Finset.mem_filter.mp hH).2
  have hL_rk : M.rk L = 2 := (lemma51_structure M hS hr hconn hntp).2.1 H hH_t2 |>.1
  have hdeg_le_b : g2Deg M H ≤ b := by
    refine Finset.card_le_card fun K hK => ?_
    have hk := Finset.mem_filter.mp (Finset.mem_filter.mp hK).1
    exact (mem_hypsAbove_iff M).mpr ⟨(M.mem_flats_iff).mp hk.1, hk.2, (g2_adj_compl_subset M hH4 hK).2⟩
  have hb_ge4 : 4 ≤ b := le_trans hd_ge4 hdeg_le_b
  obtain ⟨hNS, hNr, hW1, hW2, _, _⟩ := contractFlat_line_stats M hS hr (M.isFlat_cl Hᶜ) hL_rk
  obtain ⟨hnb, hcl4, hcl5, hcl6⟩ := rank3_small_lines_classify (M.contractFlat (M.isFlat_cl Hᶜ)) hNS hNr
  have he2_tr := contractFlat_line_deg_counts M hr (M.isFlat_cl Hᶜ) hL_rk 2
  have hn3_tr := contractFlat_line_deg_counts M hr (M.isFlat_cl Hᶜ) hL_rk 3
  have hn_eq : Fintype.card (M.CoverAtom L) = n := by
    dsimp only [n]
    rw [← hW1, simple_rank1_flats _ hNS, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have hnb' : n ≤ b := by rwa [hn_eq, hW2] at hnb
  have hn3_le_n : ((planesAbove M L).filter (fun P => (hypsAbove M P).card = 3)).card ≤ n :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hfd_gen : (b : ℤ) * ((b : ℤ) - 8) + 3 ≤ fourDelta M H := by
    dsimp only [fourDelta]
    have h1 : (g2Deg M H : ℤ) ≤ (b : ℤ) := by exact_mod_cast hdeg_le_b
    have h2 : (((planesAbove M L).filter (fun P => (hypsAbove M P).card = 3)).card : ℤ) ≤ (b : ℤ) := by
      exact_mod_cast le_trans hn3_le_n hnb'
    have h3 : (0 : ℤ) ≤ (((planesAbove M L).filter (fun P => (hypsAbove M P).card = 2)).card : ℤ) :=
      Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (if L ∈ u4Set M then (2 : ℤ) else 0) := by split_ifs <;> norm_num
    dsimp only [L, b] at h1 h2 h3 h4 ⊢
    linarith only [h1, h2, h3, h4]
  have h8 : 8 ≤ b → 3 ≤ fourDelta M H := fun hb8 => by
    have hbz : (8 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb8
    nlinarith only [hfd_gen, hbz]
  have h4 : b = 4 → fourDelta M H = -1 := fun hb4 => by
    obtain ⟨hn4, he2, hn3⟩ := hcl4 (by rwa [hW2])
    rw [he2_tr] at he2; rw [hn3_tr] at hn3
    have hnotU4 : L ∉ u4Set M := fun hu => by have := ((mem_u4Set_iff M).mp hu).2.2.2; omega
    have hd4 : g2Deg M H = 4 := by omega
    dsimp only [fourDelta]
    dsimp only [L, b] at hb4 he2 hn3 hnotU4 ⊢
    simp only [hnotU4, ↓reduceIte]
    rw [hb4, he2, hn3, hd4]; norm_num
  have h5 : b = 5 → 6 ≤ fourDelta M H := fun hb5 => by
    obtain ⟨hn5, he2, hn3⟩ := hcl5 (by rwa [hW2])
    rw [he2_tr] at he2; rw [hn3_tr] at hn3
    have hnotU4 : L ∉ u4Set M := fun hu => by have := ((mem_u4Set_iff M).mp hu).2.2.2; omega
    have hdz : (g2Deg M H : ℤ) ≤ 5 := by exact_mod_cast (by omega : g2Deg M H ≤ 5)
    dsimp only [fourDelta]
    dsimp only [L, b] at hb5 he2 hn3 hnotU4 ⊢
    simp only [hnotU4, ↓reduceIte]
    rw [hb5, he2, hn3]; push_cast; linarith only [hdz]
  have h6 : b = 6 → (n = 6 ∧ 13 ≤ fourDelta M H) ∨
      (L ∈ u4Set M ∧ fourDelta M H = 3 - (g2Deg M H : ℤ) ∧ -3 ≤ fourDelta M H) ∨
      (n = 5 ∧ fourDelta M H = 3 - (g2Deg M H : ℤ) ∧ -3 ≤ fourDelta M H) := fun hb6 => by
    rcases hcl6 (by rwa [hW2]) with ⟨hn6, he2, hn3⟩ | ⟨hn4, he2, hn3⟩ | ⟨hn5, he2, hn3⟩
    · left
      rw [hn_eq] at hn6; rw [he2_tr] at he2; rw [hn3_tr] at hn3
      have hnotU4 : L ∉ u4Set M := fun hu => by have := ((mem_u4Set_iff M).mp hu).2.2.1; omega
      refine ⟨hn6, ?_⟩
      have hdz : (g2Deg M H : ℤ) ≤ 6 := by exact_mod_cast (by omega : g2Deg M H ≤ 6)
      dsimp only [fourDelta]
      dsimp only [L, b] at hb6 he2 hn3 hnotU4 ⊢
      simp only [hnotU4, ↓reduceIte]
      rw [hb6, he2, hn3]; push_cast; linarith only [hdz]
    · right; left
      rw [hn_eq] at hn4; rw [he2_tr] at he2; rw [hn3_tr] at hn3
      have hU4 : L ∈ u4Set M := (mem_u4Set_iff M).mpr ⟨M.isFlat_cl _, hL_rk, hn4, hb6⟩
      have hdz : (g2Deg M H : ℤ) ≤ 6 := by exact_mod_cast (by omega : g2Deg M H ≤ 6)
      have hfd : fourDelta M H = 3 - (g2Deg M H : ℤ) := by
        dsimp only [fourDelta]
        dsimp only [L, b] at hb6 he2 hn3 hU4 ⊢
        simp only [hU4, ↓reduceIte]
        rw [hb6, he2, hn3]; push_cast; ring
      exact ⟨hU4, hfd, by linarith only [hfd, hdz]⟩
    · right; right
      rw [hn_eq] at hn5; rw [he2_tr] at he2; rw [hn3_tr] at hn3
      have hnotU4 : L ∉ u4Set M := fun hu => by have := ((mem_u4Set_iff M).mp hu).2.2.1; omega
      have hdz : (g2Deg M H : ℤ) ≤ 6 := by exact_mod_cast (by omega : g2Deg M H ≤ 6)
      have hfd : fourDelta M H = 3 - (g2Deg M H : ℤ) := by
        dsimp only [fourDelta]
        dsimp only [L, b] at hb6 he2 hn3 hnotU4 ⊢
        simp only [hnotU4, ↓reduceIte]
        rw [hb6, he2, hn3]; push_cast; ring
      exact ⟨hn5, hfd, by linarith only [hfd, hdz]⟩
  have hge_m4 : -4 ≤ fourDelta M H := by
    by_cases hb8 : 8 ≤ b
    · linarith only [h8 hb8]
    · by_cases hb7 : b = 7
      · rw [hb7] at hfd_gen; norm_num at hfd_gen; linarith only [hfd_gen]
      · have hb456 : b = 4 ∨ b = 5 ∨ b = 6 := by omega
        rcases hb456 with h | h | h
        · linarith only [h4 h]
        · linarith only [h5 h]
        · rcases h6 h with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> linarith only [h']
  exact ⟨hdeg_le_b, hb_ge4, hge_m4, h8, h6, h5, h4⟩

/-! ### 2. Lemma 5.2(2): Two Covering Lines and Exclusive Cross-Hyperplane Credit -/

/-- Exclusive degree-`≤ 1` cross-hyperplane credit set for `H ∈ 𝒯₂(M)`: hyperplanes `X`
containing `L_H = cl(Hᶜ)` with `deg_{G₂}(X) ≤ 1` that contain NO `L_{H''}` for `H'' ∈ 𝒯₂ \ {H}`. -/
noncomputable def credSet (M : FinMatroid α) (H : Finset α) : Finset (Finset α) :=
  (hypsAbove M (M.cl Hᶜ)).filter (fun X =>
    g2Deg M X ≤ 1 ∧ ∀ H'' ∈ t2Set M, H'' ≠ H → ¬ (M.cl H''ᶜ ⊆ X))

lemma credSet_disjoint (M : FinMatroid α) {H₁ H₂ : Finset α}
    (_h1 : H₁ ∈ t2Set M) (h2 : H₂ ∈ t2Set M) (hne : H₁ ≠ H₂) :
    Disjoint (credSet M H₁) (credSet M H₂) :=
  Finset.disjoint_left.mpr fun _X hX1 hX2 =>
    (Finset.mem_filter.mp hX1).2.2 H₂ h2 hne.symm
      ((mem_hypsAbove_iff M).mp (Finset.mem_filter.mp hX2).1).2.2

/-- Structure of a simple rank-3 matroid `N` covered by two distinct lines `A, B` (`A ∪ B = univ`):
exact line count `W₂(N) = 2 + |A \ B| * |B \ A|` and explicit cross-line bijection. -/
private lemma rank3_two_covering_lines {β : Type*} [Fintype β] [DecidableEq β]
    (N : FinMatroid β) (hS : N.IsSimple) (_hr : N.rank = 3)
    {A B : Finset β} (hA : N.IsFlat A) (hB : N.IsFlat B) (hrA : N.rk A = 2) (hrB : N.rk B = 2)
    (hneAB : A ≠ B) (hcov : A ∪ B = Finset.univ) :
    let L2 := N.flats.filter (fun L => N.rk L = 2)
    let C := ((A \ B) ×ˢ (B \ A)).image (fun q => ({q.1, q.2} : Finset β))
    (A ∩ B).card ≤ 1 ∧
    L2 = insert A (insert B C) ∧
    L2.card = 2 + (A \ B).card * (B \ A).card ∧
    (A ∩ B = ∅ → ∀ p : β,
      (L2.filter (fun L => p ∈ L)).card = if p ∈ A then 1 + B.card else 1 + A.card) ∧
    (∀ o : β, A ∩ B = {o} →
      (L2.filter (fun L => o ∈ L)).card = 2 ∧
      (∀ a ∈ A \ B, (L2.filter (fun L => a ∈ L)).card = 1 + (B \ A).card) ∧
      (∀ b ∈ B \ A, (L2.filter (fun L => b ∈ L)).card = 1 + (A \ B).card)) := by
  intro L2 C
  have hline_uniq : ∀ {L : Finset β}, L ∈ L2 → ∀ {x y : β}, x ≠ y → x ∈ L → y ∈ L →
      N.cl ({x, y} : Finset β) = L := fun {L} hL {x y} hxy hxL hyL =>
    N.eq_of_subset_of_rk_eq (N.isFlat_cl _)
      (N.cl_subset_of_isFlat ((N.mem_flats_iff).mp (Finset.mem_filter.mp hL).1)
        (Finset.insert_subset hxL (Finset.singleton_subset_iff.mpr hyL)))
      (by rw [N.rk_cl, simple_rk_pair N hS hxy, (Finset.mem_filter.mp hL).2])
  have hAmem : A ∈ L2 := Finset.mem_filter.mpr ⟨(N.mem_flats_iff).mpr hA, hrA⟩
  have hBmem : B ∈ L2 := Finset.mem_filter.mpr ⟨(N.mem_flats_iff).mpr hB, hrB⟩
  have hAB_le1 : (A ∩ B).card ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (A ∩ B).card)
    exact hneAB ((hline_uniq hAmem hxy (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1).symm.trans
      (hline_uniq hBmem hxy (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2))
  have hL2_eq : L2 = insert A (insert B C) := by
    ext L
    simp only [C, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff]
    constructor
    · intro hL
      by_cases hLA : L = A
      · exact Or.inl hLA
      by_cases hLB : L = B
      · exact Or.inr (Or.inl hLB)
      right; right
      have hnotA : ¬ (L ⊆ A) := fun hs => hLA (N.eq_of_subset_of_rk_eq
        ((N.mem_flats_iff).mp (Finset.mem_filter.mp hL).1) hs (by rw [(Finset.mem_filter.mp hL).2, hrA]))
      have hnotB : ¬ (L ⊆ B) := fun hs => hLB (N.eq_of_subset_of_rk_eq
        ((N.mem_flats_iff).mp (Finset.mem_filter.mp hL).1) hs (by rw [(Finset.mem_filter.mp hL).2, hrB]))
      obtain ⟨b, hbL, hbnotA⟩ := Finset.not_subset.mp hnotA
      obtain ⟨a, haL, hanotB⟩ := Finset.not_subset.mp hnotB
      have haA : a ∈ A := by
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ a) with h | h
        · exact h
        · exact (hanotB h).elim
      have hbB : b ∈ B := by
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ b) with h | h
        · exact (hbnotA h).elim
        · exact h
      refine ⟨(a, b), ⟨⟨haA, hanotB⟩, ⟨hbB, hbnotA⟩⟩, ?_⟩
      apply Finset.Subset.antisymm
      · exact Finset.insert_subset haL (Finset.singleton_subset_iff.mpr hbL)
      · intro x hxL
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with hxA | hxB
        · by_cases hxa : x = a
          · exact hxa ▸ Finset.mem_insert_self a {b}
          · exfalso; exact hLA ((hline_uniq hL hxa hxL haL).symm.trans (hline_uniq hAmem hxa hxA haA))
        · by_cases hxb : x = b
          · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          · exfalso; exact hLB ((hline_uniq hL hxb hxL hbL).symm.trans (hline_uniq hBmem hxb hxB hbB))
    · rintro (rfl | rfl | ⟨⟨a, b⟩, ⟨⟨haA, hanotB⟩, ⟨hbB, hbnotA⟩⟩, rfl⟩)
      · exact hAmem
      · exact hBmem
      · have hab : a ≠ b := fun h => hanotB (h ▸ hbB)
        have hcl_mem : N.cl ({a, b} : Finset β) ∈ L2 :=
          Finset.mem_filter.mpr ⟨(N.mem_flats_iff).mpr (N.isFlat_cl _), by rw [N.rk_cl, simple_rk_pair N hS hab]⟩
        have hcl_eq : N.cl ({a, b} : Finset β) = {a, b} := by
          apply Finset.Subset.antisymm _ (N.subset_cl _)
          intro x hx
          rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with hxA | hxB
          · by_cases hxa : x = a
            · exact hxa ▸ Finset.mem_insert_self a {b}
            · exfalso
              exact hbnotA (((hline_uniq hcl_mem hxa hx (N.subset_cl _ (by simp))).symm.trans
                (hline_uniq hAmem hxa hxA haA)) ▸ N.subset_cl _ (by simp))
          · by_cases hxb : x = b
            · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            · exfalso
              exact hanotB (((hline_uniq hcl_mem hxb hx (N.subset_cl _ (by simp))).symm.trans
                (hline_uniq hBmem hxb hxB hbB)) ▸ N.subset_cl _ (by simp))
        rwa [← hcl_eq]
  have hinjC : Set.InjOn (fun q : β × β => ({q.1, q.2} : Finset β))
      ((((A \ B) ×ˢ (B \ A) : Finset (β × β)) : Set (β × β))) := fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq => by
    have hm1 := Finset.mem_product.mp h1; have hm2 := Finset.mem_product.mp h2
    dsimp only at hm1 hm2 heq
    have h1a := Finset.mem_sdiff.mp hm1.1; have h1b := Finset.mem_sdiff.mp hm1.2
    have h2a := Finset.mem_sdiff.mp hm2.1; have h2b := Finset.mem_sdiff.mp hm2.2
    have ha_eq : a1 = a2 := by
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self a1 {b1}) with h | h
      · exact h
      · exact (h2b.2 ((Finset.mem_singleton.mp h) ▸ h1a.1)).elim
    have hb_eq : b1 = b2 := by
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)) with h | h
      · exact (h2a.2 (h ▸ h1b.1)).elim
      · exact Finset.mem_singleton.mp h
    exact Prod.ext ha_eq hb_eq
  have hAnotC : A ∉ C := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hp, heq⟩
    have hp' := Finset.mem_product.mp hp
    dsimp only at hp' heq
    exact (Finset.mem_sdiff.mp hp'.2).2
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hBnotC : B ∉ C := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hp, heq⟩
    have hp' := Finset.mem_product.mp hp
    dsimp only at hp' heq
    exact (Finset.mem_sdiff.mp hp'.1).2
      (heq ▸ Finset.mem_insert_self a {b})
  have hb_card : L2.card = 2 + (A \ B).card * (B \ A).card := by
    rw [hL2_eq, Finset.card_insert_of_notMem (by simp [hneAB, hAnotC]),
      Finset.card_insert_of_notMem hBnotC, Finset.card_image_of_injOn hinjC, Finset.card_product]
    omega
  -- Point degrees for `a ∈ A \ B` and `b ∈ B \ A`:
  have hdeg_a : ∀ a ∈ A \ B, (L2.filter (fun L => a ∈ L)).card = 1 + (B \ A).card := by
    intro a ha
    have ha' := Finset.mem_sdiff.mp ha
    have hf : L2.filter (fun L => a ∈ L) = insert A ((B \ A).image (fun b => ({a, b} : Finset β))) := by
      rw [hL2_eq]; ext L; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_product, Finset.mem_sdiff]
      constructor
      · rintro ⟨rfl | rfl | ⟨⟨a', b'⟩, ⟨⟨ha'A, ha'nB⟩, ⟨hb'B, hb'nA⟩⟩, rfl⟩, haIn⟩
        · exact Or.inl rfl
        · exact (ha'.2 haIn).elim
        · right
          dsimp only at haIn
          rcases Finset.mem_insert.mp haIn with rfl | hb'
          · exact ⟨b', ⟨hb'B, hb'nA⟩, rfl⟩
          · exact (hb'nA ((Finset.mem_singleton.mp hb') ▸ ha'.1)).elim
      · rintro (rfl | ⟨b', ⟨hb'B, hb'nA⟩, rfl⟩)
        · exact ⟨Or.inl rfl, ha'.1⟩
        · exact ⟨Or.inr (Or.inr ⟨(a, b'), ⟨ha', ⟨hb'B, hb'nA⟩⟩, rfl⟩), Finset.mem_insert_self a {b'}⟩
    have hAnot : A ∉ (B \ A).image (fun b => ({a, b} : Finset β)) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨b, hb, heq⟩
      exact (Finset.mem_sdiff.mp hb).2 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hinj : Set.InjOn (fun b => ({a, b} : Finset β)) ((B \ A : Finset β) : Set β) :=
        fun b1 h1 b2 h2 heq => by
      dsimp only at heq
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)) with h | h
      · exact ((Finset.mem_sdiff.mp h1).2 (h ▸ ha'.1)).elim
      · exact Finset.mem_singleton.mp h
    rw [hf, Finset.card_insert_of_notMem hAnot, Finset.card_image_of_injOn hinj]; omega
  have hdeg_b : ∀ b ∈ B \ A, (L2.filter (fun L => b ∈ L)).card = 1 + (A \ B).card := by
    intro b hb
    have hb' := Finset.mem_sdiff.mp hb
    have hf : L2.filter (fun L => b ∈ L) = insert B ((A \ B).image (fun a => ({a, b} : Finset β))) := by
      rw [hL2_eq]; ext L; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_product, Finset.mem_sdiff]
      constructor
      · rintro ⟨rfl | rfl | ⟨⟨a', b'⟩, ⟨⟨ha'A, ha'nB⟩, ⟨hb'B, hb'nA⟩⟩, rfl⟩, hbIn⟩
        · exact (hb'.2 hbIn).elim
        · exact Or.inl rfl
        · right
          dsimp only at hbIn
          rcases Finset.mem_insert.mp hbIn with ha' | hb'
          · exact (ha'nB (ha' ▸ hb'.1)).elim
          · exact ⟨a', ⟨ha'A, ha'nB⟩, by rw [Finset.mem_singleton.mp hb']⟩
      · rintro (rfl | ⟨a', ⟨ha'A, ha'nB⟩, rfl⟩)
        · exact ⟨Or.inr (Or.inl rfl), hb'.1⟩
        · exact ⟨Or.inr (Or.inr ⟨(a', b), ⟨⟨ha'A, ha'nB⟩, hb'⟩, rfl⟩),
            Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    have hBnot : B ∉ (A \ B).image (fun a => ({a, b} : Finset β)) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
      exact (Finset.mem_sdiff.mp ha).2 (heq ▸ Finset.mem_insert_self a {b})
    have hinj : Set.InjOn (fun a => ({a, b} : Finset β)) ((A \ B : Finset β) : Set β) :=
        fun a1 h1 a2 h2 heq => by
      dsimp only at heq
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self a1 {b}) with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp h1).2 ((Finset.mem_singleton.mp h) ▸ hb'.1)).elim
    rw [hf, Finset.card_insert_of_notMem hBnot, Finset.card_image_of_injOn hinj]; omega
  refine ⟨hAB_le1, hL2_eq, hb_card, ?_, ?_⟩
  · intro hdisj p
    have hAs : A \ B = A := by ext x; simp only [Finset.mem_sdiff]; exact ⟨fun h => h.1, fun hx => ⟨hx, fun hxB => Finset.notMem_empty x (hdisj ▸ Finset.mem_inter.mpr ⟨hx, hxB⟩)⟩⟩
    have hBs : B \ A = B := by ext x; simp only [Finset.mem_sdiff]; exact ⟨fun h => h.1, fun hx => ⟨hx, fun hxA => Finset.notMem_empty x (hdisj ▸ Finset.mem_inter.mpr ⟨hxA, hx⟩)⟩⟩
    by_cases hpA : p ∈ A
    · simp only [hpA, ↓reduceIte]; rw [← hBs]; exact hdeg_a p (hAs.symm ▸ hpA)
    · simp only [hpA, ↓reduceIte]
      have hpB : p ∈ B := by
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ p) with h | h
        · exact (hpA h).elim
        · exact h
      rw [← hAs]; exact hdeg_b p (hBs.symm ▸ hpB)
  · intro o ho
    have hoA : o ∈ A := (Finset.mem_inter.mp (ho ▸ Finset.mem_singleton_self o)).1
    have hoB : o ∈ B := (Finset.mem_inter.mp (ho ▸ Finset.mem_singleton_self o)).2
    refine ⟨?_, hdeg_a, hdeg_b⟩
    have hf : L2.filter (fun L => o ∈ L) = {A, B} := by
      rw [hL2_eq]; ext L; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | ⟨⟨a, b⟩, ⟨⟨_, hanB⟩, ⟨_, hbnA⟩⟩, rfl⟩, hoIn⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · dsimp only at hoIn
          rcases Finset.mem_insert.mp hoIn with h | h
          · exact (hanB (h ▸ hoB)).elim
          · exact (hbnA ((Finset.mem_singleton.mp h) ▸ hoA)).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hoA⟩
        · exact ⟨Or.inr (Or.inl rfl), hoB⟩
    rw [hf, Finset.card_pair hneAB]

/-- **Lemma 5.2(2):** Whenever `H ∈ 𝒯₂^{≥4}(M)` and `H' ∈ 𝒯₂(M) \ {H}` (with `K := cl(L_H ∪ L_{H'})`):
1. `b_H = 7 → 22 ≤ fourDelta M H`.
2. `L_H ∈ u4Set M ∧ L_H ∩ H = ∅ → -2 ≤ fourDelta M H`.
3. `L_H ∈ u4Set M ∧ (L_H ∩ H).Nonempty → L_{H'} ∉ u4Set M`.
4. `n_H = 5 ∧ b_H = 6 → 2 ≤ (credSet M H).card`. -/
lemma lemma52_part2 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    (hconn : M.IsConnected) (hntp : ¬ M.IsTwoPlaneUnion)
    {H H' : Finset α} (hH : H ∈ t2Ge4Set M) (hH' : H' ∈ t2Set M) (hne : H' ≠ H) :
    let L := M.cl Hᶜ
    let L' := M.cl H'ᶜ
    let b := (hypsAbove M L).card
    let n := (planesAbove M L).card
    (b = 7 → 22 ≤ fourDelta M H) ∧
    (L ∈ u4Set M → L ∩ H = ∅ → -2 ≤ fourDelta M H) ∧
    (L ∈ u4Set M → (L ∩ H).Nonempty → L' ∉ u4Set M) ∧
    (n = 5 → b = 6 → 2 ≤ (credSet M H).card) := by
  intro L L' b n
  have hHt2 := (Finset.mem_filter.mp hH).1
  have hH4 := (Finset.mem_filter.mp hHt2).1
  have hHf := (M.mem_flats_iff).mp (Finset.mem_filter.mp hH4).1
  have hHr := (Finset.mem_filter.mp hH4).2
  have hH'4 := (Finset.mem_filter.mp hH').1
  have hH'f := (M.mem_flats_iff).mp (Finset.mem_filter.mp hH'4).1
  have hH'r := (Finset.mem_filter.mp hH'4).2
  obtain ⟨_, h51_2, h51_3, _, _⟩ := lemma51_structure M hS hr hconn hntp
  have hLr : M.rk L = 2 := (h51_2 H hHt2).1
  have hL'r : M.rk L' = 2 := (h51_2 H' hH').1
  obtain ⟨hU4, hdisjLL', hLinH', hL'inH, _⟩ := h51_3 H hHt2 H' hH' hne.symm
  let K := M.cl (L ∪ L')
  have hKr : M.rk K = 4 := by rw [M.rk_cl, hU4]
  have hL_sub_K : L ⊆ K := Finset.subset_union_left.trans (M.subset_cl _)
  have hL'_sub_K : L' ⊆ K := Finset.subset_union_right.trans (M.subset_cl _)
  have hH'neK : H' ≠ K := by
    intro heq
    have hH'c_sub : H'ᶜ ⊆ H' := heq.symm ▸ ((M.subset_cl H'ᶜ).trans hL'_sub_K)
    have hH'u : H' = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hnot; exact hnot (hH'c_sub (Finset.mem_compl.mpr hnot))
    rw [hH'u] at hH'r; change M.rank = 4 at hH'r; omega
  have hcov_E : H' ∪ K = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ H'
    · exact Or.inl hx
    · exact Or.inr (hL'_sub_K (M.subset_cl H'ᶜ (Finset.mem_compl.mpr hx)))
  -- Set up the two covering lines `A, B` in `N := M.contractFlat (M.isFlat_cl Hᶜ)`.
  let hLf : M.IsFlat L := M.isFlat_cl Hᶜ
  let N := M.contractFlat hLf
  obtain ⟨hNS, hNr, hW1, hW2, _, _⟩ := contractFlat_line_stats M hS hr hLf hLr
  let A := M.flatToCover L H'
  let B := M.flatToCover L K
  have hAf : N.IsFlat A := M.isFlat_flatToCover_of_isFlat hLf hH'f hLinH'
  have hBf : N.IsFlat B := M.isFlat_flatToCover_of_isFlat hLf (M.isFlat_cl _) hL_sub_K
  have hAr : N.rk A = 2 := by
    have hA_lift : M.liftCover L A = H' := M.liftCover_flatToCover hLf hH'f hLinH'
    simp [N, contractFlat_rk, hA_lift, hH'r, hLr]
  have hBr : N.rk B = 2 := by
    have hB_lift : M.liftCover L B = K := M.liftCover_flatToCover hLf (M.isFlat_cl _) hL_sub_K
    simp [N, contractFlat_rk, hB_lift, hKr, hLr]
  have hABne : A ≠ B := fun h => hH'neK (by
    have := congrArg (M.liftCover L) h
    rwa [M.liftCover_flatToCover hLf hH'f hLinH', M.liftCover_flatToCover hLf (M.isFlat_cl _) hL_sub_K] at this)
  have hABcov : A ∪ B = Finset.univ := by
    ext P; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hPsl := (M.mem_slice_iff).mp P.2
    have hnot : ¬ (P.1 ⊆ L) := fun hs => by have := M.rk_mono hs; omega
    obtain ⟨x, hxP, hxnotL⟩ := Finset.not_subset.mp hnot
    have hPeq : M.cl (insert x L) = P.1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hPsl.1 (Finset.insert_subset hxP hPsl.2.1))
      (by rw [rk_cl_insert_eq_succ M hLf hxnotL, hLr]; omega)
    rcases Finset.mem_union.mp (hcov_E ▸ Finset.mem_univ x) with hx1 | hx2
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq ▸ M.cl_subset_of_isFlat hH'f (Finset.insert_subset hx1 hLinH')⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset hx2 hL_sub_K)⟩
  obtain ⟨hAB_le1, hL2_eq, hb_eq, hdeg_disj, hdeg_meet⟩ :=
    rank3_two_covering_lines N hNS hNr hAf hBf hAr hBr hABne hABcov
  have hA_ge2 : 2 ≤ A.card := by have := N.rk_le_card A; omega
  have hB_ge2 : 2 ≤ B.card := by have := N.rk_le_card B; omega
  have hn_eq : Fintype.card (M.CoverAtom L) = n := by
    dsimp only [n]
    rw [← hW1, simple_rank1_flats _ hNS, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have hb_eq' : b = 2 + (A \ B).card * (B \ A).card := by
    dsimp only [b]; rwa [← hW2]
  have hn_sum : n = (A \ B).card + (B \ A).card + (A ∩ B).card := by
    have hc := finset_card_union_decomp A B
    rw [hABcov, Finset.card_univ, hn_eq] at hc
    exact hc
  have hAs : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hBs : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have he2_tr := contractFlat_line_deg_counts M hr hLf hLr 2
  have hn3_tr := contractFlat_line_deg_counts M hr hLf hLr 3
  -- Prove the 4 parts of Lemma 5.2(2):
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (i): `b = 7 → 22 ≤ fourDelta M H`.
    intro hb7
    have hmul5 : (A \ B).card * (B \ A).card = 5 := by omega
    have hab_cases : ((A \ B).card = 1 ∧ (B \ A).card = 5) ∨ ((A \ B).card = 5 ∧ (B \ A).card = 1) := by
      have hpos : 0 < (B \ A).card := by
        by_contra h0; have : (B \ A).card = 0 := by omega
        rw [this, mul_zero] at hmul5; omega
      have h1 : (A \ B).card ≤ 5 := by
        have := Nat.le_mul_of_pos_right (A \ B).card hpos; omega
      have hc : (A \ B).card = 0 ∨ (A \ B).card = 1 ∨ (A \ B).card = 2 ∨
          (A \ B).card = 3 ∨ (A \ B).card = 4 ∨ (A \ B).card = 5 := by omega
      rcases hc with h | h | h | h | h | h <;> rw [h] at hmul5 <;> omega
    have hAB1 : (A ∩ B).card = 1 := by rcases hab_cases with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    obtain ⟨o, ho⟩ := Finset.card_eq_one.mp hAB1
    obtain ⟨hdo, hda, hdb⟩ := hdeg_meet o ho
    have he2_6 : ((planesAbove M L).filter (fun P => (hypsAbove M P).card = 2)).card = 6 := by
      rw [← he2_tr]
      rcases hab_cases with ⟨h1, h5⟩ | ⟨h5, h1⟩
      · have hset : Finset.univ.filter (fun P : M.CoverAtom L =>
            ((N.flats.filter (fun S => N.rk S = 2)).filter (fun S => P ∈ S)).card = 2) =
            insert o (B \ A) := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hd2
            by_cases hPo : P = o
            · exact Or.inl hPo
            · right
              rcases Finset.mem_union.mp (hABcov ▸ Finset.mem_univ P) with hA' | hB'
              · by_cases hPB : P ∈ B
                · exact (hPo (Finset.mem_singleton.mp (ho ▸ Finset.mem_inter.mpr ⟨hA', hPB⟩))).elim
                · have := hda P (Finset.mem_sdiff.mpr ⟨hA', hPB⟩); omega
              · have hPnA : P ∉ A := fun hPA => hPo (Finset.mem_singleton.mp (ho ▸ Finset.mem_inter.mpr ⟨hPA, hB'⟩))
                exact Finset.mem_sdiff.mpr ⟨hB', hPnA⟩
          · rintro (rfl | hP)
            · exact hdo
            · have := hdb P hP; omega
        have honot : o ∉ B \ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (ho ▸ Finset.mem_singleton_self o)).1
        rw [hset, Finset.card_insert_of_notMem honot, h5]
      · have hset : Finset.univ.filter (fun P : M.CoverAtom L =>
            ((N.flats.filter (fun S => N.rk S = 2)).filter (fun S => P ∈ S)).card = 2) =
            insert o (A \ B) := by
          ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hd2
            by_cases hPo : P = o
            · exact Or.inl hPo
            · right
              rcases Finset.mem_union.mp (hABcov ▸ Finset.mem_univ P) with hA' | hB'
              · have hPnB : P ∉ B := fun hPB => hPo (Finset.mem_singleton.mp (ho ▸ Finset.mem_inter.mpr ⟨hA', hPB⟩))
                exact Finset.mem_sdiff.mpr ⟨hA', hPnB⟩
              · by_cases hPA : P ∈ A
                · exact (hPo (Finset.mem_singleton.mp (ho ▸ Finset.mem_inter.mpr ⟨hPA, hB'⟩))).elim
                · have := hdb P (Finset.mem_sdiff.mpr ⟨hB', hPA⟩); omega
          · rintro (rfl | hP)
            · exact hdo
            · have := hda P hP; omega
        have honot : o ∉ A \ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (ho ▸ Finset.mem_singleton_self o)).2
        rw [hset, Finset.card_insert_of_notMem honot, h5]
    have hn3_0 : ((planesAbove M L).filter (fun P => (hypsAbove M P).card = 3)).card = 0 := by
      rw [← hn3_tr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P _
      by_cases hPo : P = o
      · rw [hPo, hdo]; omega
      · rcases Finset.mem_union.mp (hABcov ▸ Finset.mem_univ P) with hA' | hB'
        · have hPnB : P ∉ B := fun hPB => hPo (Finset.mem_singleton.mp (ho ▸ Finset.mem_inter.mpr ⟨hA', hPB⟩))
          have := hda P (Finset.mem_sdiff.mpr ⟨hA', hPnB⟩)
          dsimp only [N] at this
          rcases hab_cases with ⟨h1, h5⟩ | ⟨h5, h1⟩ <;> omega
        · have hPnA : P ∉ A := fun hPA => hPo (Finset.mem_singleton.mp (ho ▸ Finset.mem_inter.mpr ⟨hPA, hB'⟩))
          have := hdb P (Finset.mem_sdiff.mpr ⟨hB', hPnA⟩)
          dsimp only [N] at this
          rcases hab_cases with ⟨h1, h5⟩ | ⟨h5, h1⟩ <;> omega
    have hnotU4 : L ∉ u4Set M := fun hu => by have := ((mem_u4Set_iff M).mp hu).2.2.2; omega
    have hd_le7 : g2Deg M H ≤ 7 := by
      have := (lemma52_part1 M hS hr hconn hntp hH).1
      change g2Deg M H ≤ b at this; omega
    have hdz : (g2Deg M H : ℤ) ≤ 7 := by exact_mod_cast hd_le7
    dsimp only [fourDelta]
    dsimp only [L, b] at hb7 he2_6 hn3_0 hnotU4 ⊢
    simp only [hnotU4, ↓reduceIte]
    rw [hb7, he2_6, hn3_0]; push_cast; linarith only [hdz]
  · -- Part (ii): `L ∈ u4Set M ∧ L ∩ H = ∅ → -2 ≤ fourDelta M H`.
    intro hU4 hLH_empty
    have hu := (mem_u4Set_iff M).mp hU4
    have hn4 : n = 4 := hu.2.2.1
    have hb6 : b = 6 := hu.2.2.2
    have hAB0 : (A ∩ B).card = 0 := by
      by_contra hne0
      have h1 : (A ∩ B).card = 1 := by omega
      have hsum3 : (A \ B).card + (B \ A).card = 3 := by omega
      have hmul4 : (A \ B).card * (B \ A).card = 4 := by omega
      have hc : (A \ B).card = 0 ∨ (A \ B).card = 1 ∨ (A \ B).card = 2 ∨ (A \ B).card = 3 := by omega
      rcases hc with h | h | h | h <;> rw [h] at hsum3 hmul4 <;> omega
    have hAB_emp : A ∩ B = ∅ := Finset.card_eq_zero.mp hAB0
    have hH'K_eq : H' ∩ K = L := by
      have h1 := M.liftCover_inter hLf A B
      rw [hAB_emp, M.liftCover_empty, M.liftCover_flatToCover hLf hH'f hLinH',
        M.liftCover_flatToCover hLf (M.isFlat_cl _) hL_sub_K] at h1
      exact h1.symm
    have hKH_sub : K ∩ H ⊆ L' := fun x hx => by
      have hxK := (Finset.mem_inter.mp hx).1; have hxH := (Finset.mem_inter.mp hx).2
      by_cases hxH' : x ∈ H'
      · have hxL : x ∈ L := hH'K_eq ▸ Finset.mem_inter.mpr ⟨hxH', hxK⟩
        exact (Finset.notMem_empty x (hLH_empty ▸ Finset.mem_inter.mpr ⟨hxL, hxH⟩)).elim
      · exact M.subset_cl H'ᶜ (Finset.mem_compl.mpr hxH')
    have hK_not_nbhd : K ∉ g2Nbhd M H := fun hKm => by
      have hP3 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hKm).2.2).1
      have hle2 : M.rk (H ∩ K) ≤ 2 := by
        rw [Finset.inter_comm]; exact le_trans (M.rk_mono hKH_sub) (le_of_eq hL'r)
      omega
    have hnbhd_sub : g2Nbhd M H ⊆ (hypsAbove M L).erase K := by
      intro X hX
      refine Finset.mem_erase.mpr ⟨fun h => hK_not_nbhd (h ▸ hX), ?_⟩
      have hx := Finset.mem_filter.mp (Finset.mem_filter.mp hX).1
      exact (mem_hypsAbove_iff M).mpr ⟨(M.mem_flats_iff).mp hx.1, hx.2, (g2_adj_compl_subset M hH4 hX).2⟩
    have hKmem : K ∈ hypsAbove M L := (mem_hypsAbove_iff M).mpr ⟨M.isFlat_cl _, hKr, hL_sub_K⟩
    have hd_le5 : g2Deg M H ≤ 5 := by
      have hc := Finset.card_le_card hnbhd_sub
      rw [Finset.card_erase_of_mem hKmem] at hc
      change (g2Nbhd M H).card ≤ 5; omega
    rcases (lemma52_part1 M hS hr hconn hntp hH).2.2.2.2.1 hb6 with ⟨hn6, _⟩ | ⟨_, hfd, _⟩ | ⟨hn5, _⟩
    · omega
    · have hdz : (g2Deg M H : ℤ) ≤ 5 := by exact_mod_cast hd_le5
      linarith
    · omega
  · -- Part (iii): `L ∈ u4Set M ∧ (L ∩ H).Nonempty → L' ∉ u4Set M`.
    intro _ hLH_ne hL'U4
    have hHc_ge2 : 2 ≤ Hᶜ.card := by
      have h2 := (Finset.mem_filter.mp hHt2).2
      have := M.rk_le_card Hᶜ; omega
    obtain ⟨r, hr_in⟩ := hLH_ne
    have hrL := (Finset.mem_inter.mp hr_in).1; have hrH := (Finset.mem_inter.mp hr_in).2
    have hsub : insert r Hᶜ ⊆ L := Finset.insert_subset hrL (M.subset_cl Hᶜ)
    have hrnot : r ∉ Hᶜ := fun h => (Finset.mem_compl.mp h) hrH
    have hL_ge3 : 3 ≤ L.card := by
      have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hrnot] at this; omega
    -- Distinct points of `L` give distinct covering planes of `L'` inside `K`, so `|K / L'| ≥ 3`!
    let hL'f : M.IsFlat L' := M.isFlat_cl H'ᶜ
    have hmap_in : ∀ u ∈ L, M.cl (insert u L') ∈ planesAbove M L' ∧ M.cl (insert u L') ⊆ K := by
      intro u hu
      have hunot : u ∉ L' := fun hu' => Finset.notMem_empty u (hdisjLL' ▸ Finset.mem_inter.mpr ⟨hu, hu'⟩)
      exact ⟨(mem_planesAbove_iff M).mpr ⟨M.isFlat_cl _, by rw [rk_cl_insert_eq_succ M hL'f hunot, hL'r],
        (Finset.subset_insert u L').trans (M.subset_cl _)⟩,
        M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (hL_sub_K hu) hL'_sub_K)⟩
    have hinj : Set.InjOn (fun u => M.cl (insert u L')) ((L : Finset α) : Set α) := by
      intro u hu v hv heq
      dsimp only at heq
      by_contra huv
      have hsub_L : L ⊆ M.cl (insert u L') := by
        have hL_eq : M.cl ({u, v} : Finset α) = L := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat hLf (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
          (by rw [M.rk_cl, simple_rk_pair M hS huv, hLr])
        rw [← hL_eq]
        exact M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
          (M.subset_cl _ (Finset.mem_insert_self u L'))
          (Finset.singleton_subset_iff.mpr (heq.symm ▸ M.subset_cl _ (Finset.mem_insert_self v L'))))
      have hsub_u : L ∪ L' ⊆ M.cl (insert u L') :=
        Finset.union_subset hsub_L ((Finset.subset_insert u L').trans (M.subset_cl _))
      have hunot : u ∉ L' := fun hu' => Finset.notMem_empty u (hdisjLL' ▸ Finset.mem_inter.mpr ⟨hu, hu'⟩)
      have := M.rk_mono hsub_u; rw [rk_cl_insert_eq_succ M hL'f hunot, hL'r] at this
      dsimp only [L, L'] at this; omega
    have hK_ge3 : 3 ≤ ((planesAbove M L').filter (fun P => P ⊆ K)).card := by
      have hsub_im : L.image (fun u => M.cl (insert u L')) ⊆ (planesAbove M L').filter (fun P => P ⊆ K) := by
        intro P hP; rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
        exact Finset.mem_filter.mpr (hmap_in u hu)
      have hc := Finset.card_le_card hsub_im
      rw [Finset.card_image_of_injOn hinj] at hc; omega
    -- Yet `L' ∈ u4Set M` means every hyperplane above `L'` contains EXACTLY `2` planes above `L'`!
    have hK_hyps : K ∈ hypsAbove M L' := (mem_hypsAbove_iff M).mpr ⟨M.isFlat_cl _, hKr, hL'_sub_K⟩
    obtain ⟨P₁, P₂, _, _, hP12, hfilt, _⟩ := u4_hyp_planes_eq_pair M hL'U4 hK_hyps
    rw [hfilt, Finset.card_pair hP12] at hK_ge3; omega
  · -- Part (iv): "$5$-pt tight" (`n = 5, b = 6`) → `2 ≤ (credSet M H).card`!
    intro hn5 hb6
    have hAB1 : (A ∩ B).card = 1 := by
      by_contra hne1
      have h0 : (A ∩ B).card = 0 := by omega
      have hsum5 : (A \ B).card + (B \ A).card = 5 := by omega
      have hmul4 : (A \ B).card * (B \ A).card = 4 := by omega
      have hc : (A \ B).card = 0 ∨ (A \ B).card = 1 ∨ (A \ B).card = 2 ∨
          (A \ B).card = 3 ∨ (A \ B).card = 4 ∨ (A \ B).card = 5 := by omega
      rcases hc with h | h | h | h | h | h <;> rw [h] at hsum5 hmul4 <;> omega
    have hA2 : (A \ B).card = 2 := by
      have hsum4 : (A \ B).card + (B \ A).card = 4 := by omega
      have hmul4 : (A \ B).card * (B \ A).card = 4 := by omega
      have hc : (A \ B).card = 0 ∨ (A \ B).card = 1 ∨ (A \ B).card = 2 ∨
          (A \ B).card = 3 ∨ (A \ B).card = 4 := by omega
      rcases hc with h | h | h | h | h <;> rw [h] at hsum4 hmul4 <;> omega
    have hB2 : (B \ A).card = 2 := by omega
    obtain ⟨o, ho_eq⟩ := Finset.card_eq_one.mp hAB1
    obtain ⟨a₁, a₂, ha12, ha_eq⟩ := Finset.card_eq_two.mp hA2
    obtain ⟨b₁, b₂, hb12, hb_eq⟩ := Finset.card_eq_two.mp hB2
    -- Basic memberships for `o, a₁, a₂, b₁, b₂`:
    have hoA : o ∈ A := (Finset.mem_inter.mp (ho_eq ▸ Finset.mem_singleton_self o)).1
    have hoB : o ∈ B := (Finset.mem_inter.mp (ho_eq ▸ Finset.mem_singleton_self o)).2
    have ha1_s : a₁ ∈ A \ B := ha_eq ▸ Finset.mem_insert_self a₁ {a₂}
    have ha2_s : a₂ ∈ A \ B := ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have hb1_s : b₁ ∈ B \ A := hb_eq ▸ Finset.mem_insert_self b₁ {b₂}
    have hb2_s : b₂ ∈ B \ A := hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    -- Every cross-hyperplane `Mab a b := M.liftCover L {a, b}` (`a ∈ A \ B, b ∈ B \ A`) is in
    -- `hypsAbove M L`, distinct from `H'` and `K`, and contains NO `L_{H''}` for `H'' ∈ t2Set M \ {H}`!
    let Mab : M.CoverAtom L → M.CoverAtom L → Finset α := fun a b => M.liftCover L {a, b}
    have hMab_prop : ∀ a ∈ A \ B, ∀ b ∈ B \ A,
        Mab a b ∈ hypsAbove M L ∧
        Mab a b ≠ H' ∧ Mab a b ≠ K ∧
        (∀ H'' ∈ t2Set M, H'' ≠ H → ¬ (M.cl H''ᶜ ⊆ Mab a b)) := by
      intro a ha b hb
      have hab_mem : ({a, b} : Finset (M.CoverAtom L)) ∈ N.flats.filter (fun S => N.rk S = 2) := by
        rw [hL2_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩))
      have hab_f := (N.mem_flats_iff).mp (Finset.mem_filter.mp hab_mem).1
      have hab_r : M.rk (Mab a b) = 4 := by
        have h := (Finset.mem_filter.mp hab_mem).2
        have hge : 2 ≤ M.rk (Mab a b) := hLr ▸ M.rk_mono (M.subset_liftCover L {a, b})
        dsimp only [Mab] at hge ⊢
        simp only [N, contractFlat_rk, hLr] at h; omega
      have hM_hyp : Mab a b ∈ hypsAbove M L := (mem_hypsAbove_iff M).mpr
        ⟨M.isFlat_liftCover_of_isFlat hLf hab_f, hab_r, M.subset_liftCover L {a, b}⟩
      have hneA : ({a, b} : Finset (M.CoverAtom L)) ≠ A := fun h =>
        (Finset.mem_sdiff.mp hb).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hneB : ({a, b} : Finset (M.CoverAtom L)) ≠ B := fun h =>
        (Finset.mem_sdiff.mp ha).2 (h ▸ Finset.mem_insert_self a {b})
      have hneH' : Mab a b ≠ H' := fun h => hneA (by
        rw [← M.flatToCover_liftCover_of_isFlat hLf hab_f]
        exact congrArg (M.flatToCover L) h)
      have hneK : Mab a b ≠ K := fun h => hneB (by
        rw [← M.flatToCover_liftCover_of_isFlat hLf hab_f]
        exact congrArg (M.flatToCover L) h)
      have hexcl : ∀ H'' ∈ t2Set M, H'' ≠ H → ¬ (M.cl H''ᶜ ⊆ Mab a b) := by
        intro H'' hH'' hneH hsub
        have hU4'' := (h51_3 H hHt2 H'' hH'' hneH.symm).1
        have hEq_cl : M.cl (L ∪ M.cl H''ᶜ) = Mab a b := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_liftCover_of_isFlat hLf hab_f)
            (Finset.union_subset (M.subset_liftCover L {a, b}) hsub)) (by rw [M.rk_cl, hU4'', hab_r])
        by_cases hEq' : H'' = H'
        · exact hneK (hEq_cl.symm.trans (by rw [hEq']))
        · have hL''_in_H' := (h51_3 H'' hH'' H' hH' hEq').2.2.1
          have hEq_H' : M.cl (L ∪ M.cl H''ᶜ) = H' := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
            (M.cl_subset_of_isFlat hH'f (Finset.union_subset hLinH' hL''_in_H'))
            (by rw [M.rk_cl, hU4'', hH'r])
          exact hneH' (hEq_cl.symm.trans hEq_H')
      exact ⟨hM_hyp, hneH', hneK, hexcl⟩
    -- Pairwise distinctness of the 4 cross-hyperplanes `Mab a_i b_j`:
    have hMab_inj : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ∀ a' ∈ A \ B, ∀ b' ∈ B \ A,
        Mab a b = Mab a' b' → a = a' ∧ b = b' := by
      intro a ha b hb a' ha' b' hb' heq
      have h1f : N.IsFlat {a, b} := (N.mem_flats_iff).mp (Finset.mem_filter.mp (by
        rw [hL2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)))).1
      have h2f : N.IsFlat {a', b'} := (N.mem_flats_iff).mp (Finset.mem_filter.mp (by
        rw [hL2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a', b'), Finset.mem_product.mpr ⟨ha', hb'⟩, rfl⟩)))).1
      have hset_eq : ({a, b} : Finset (M.CoverAtom L)) = {a', b'} := by
        rw [← M.flatToCover_liftCover_of_isFlat hLf h1f, ← M.flatToCover_liftCover_of_isFlat hLf h2f]
        exact congrArg (M.flatToCover L) heq
      have ha_eq : a = a' := by
        rcases Finset.mem_insert.mp (hset_eq ▸ Finset.mem_insert_self a {b}) with h | h
        · exact h
        · exact ((Finset.mem_sdiff.mp hb').2 ((Finset.mem_singleton.mp h) ▸ (Finset.mem_sdiff.mp ha).1)).elim
      have hb_eq : b = b' := by
        rcases Finset.mem_insert.mp (hset_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) with h | h
        · exact ((Finset.mem_sdiff.mp ha').2 (h ▸ (Finset.mem_sdiff.mp hb).1)).elim
        · exact Finset.mem_singleton.mp h
      exact ⟨ha_eq, hb_eq⟩
    -- Helper: if ANY cross-hyperplane `Mab a₁' b₁'` has `g2Deg ≥ 2`, then at least TWO cross-hyperplanes
    -- have `g2Deg ≤ 1` (Section 5.3 Lemma 5.2(2) proof, lines 318–324 of the paper!).
    -- Even cleaner: write a symmetric helper parameterized by `(a₁', a₂', b₁', b₂')`!
    have hdeg_ge2_yields_two : ∀ (u₁ u₂ v₁ v₂ : M.CoverAtom L),
        u₁ ∈ A \ B → u₂ ∈ A \ B → u₁ ≠ u₂ →
        v₁ ∈ B \ A → v₂ ∈ B \ A → v₁ ≠ v₂ →
        2 ≤ g2Deg M (Mab u₁ v₁) →
        (g2Deg M (Mab u₂ v₁) ≤ 1 ∧ g2Deg M (Mab u₂ v₂) ≤ 1) ∨
        (g2Deg M (Mab u₁ v₂) ≤ 1 ∧ g2Deg M (Mab u₂ v₂) ≤ 1) := by
      intro u₁ u₂ v₁ v₂ hu1 hu2 hu12 hv1 hv2 hv12 hdeg2
      have hA_eq_u : A \ B = {u₁, u₂} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hu1 (Finset.singleton_subset_iff.mpr hu2)) (by rw [hA2, Finset.card_pair hu12])).symm
      have hB_eq_v : B \ A = {v₁, v₂} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hv1 (Finset.singleton_subset_iff.mpr hv2)) (by rw [hB2, Finset.card_pair hv12])).symm
      have huniv_5 : (Finset.univ : Finset (M.CoverAtom L)) = {o, u₁, u₂, v₁, v₂} := by
        ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases Finset.mem_union.mp (hABcov ▸ Finset.mem_univ P) with hPA | hPB
        · by_cases hPB' : P ∈ B
          · exact Or.inl (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨hPA, hPB'⟩))
          · have : P ∈ ({u₁, u₂} : Finset _) := hA_eq_u ▸ Finset.mem_sdiff.mpr ⟨hPA, hPB'⟩
            rcases Finset.mem_insert.mp this with rfl | h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h)))
        · by_cases hPA' : P ∈ A
          · exact Or.inl (Finset.mem_singleton.mp (ho_eq ▸ Finset.mem_inter.mpr ⟨hPA', hPB⟩))
          · have : P ∈ ({v₁, v₂} : Finset _) := hB_eq_v ▸ Finset.mem_sdiff.mpr ⟨hPB, hPA'⟩
            rcases Finset.mem_insert.mp this with rfl | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h))))
      -- Every `x ∉ L` lies in a unique `P ∈ {o, u₁, u₂, v₁, v₂}`!
      have hpart_E : ∀ x : α, x ∉ L → ∃ P : M.CoverAtom L, x ∈ P.1 \ L := by
        intro x hxL
        let P := M.cl (insert x L)
        have hPsl : P ∈ M.slice L Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨M.isFlat_cl _, (Finset.subset_insert x L).trans (M.subset_cl _), Finset.subset_univ _,
           by rw [rk_cl_insert_eq_succ M hLf hxL, hLr]⟩
        exact ⟨⟨P, hPsl⟩, Finset.mem_sdiff.mpr ⟨M.subset_cl _ (Finset.mem_insert_self x L), hxL⟩⟩
      have hdisj_atoms : ∀ P Q : M.CoverAtom L, P ≠ Q → P.1 ∩ Q.1 = L := fun P Q hPQ =>
        M.coverAtom_inter_eq hLf hPQ
      -- Exact complement of `Mab u v`: `(o \ L) ∪ (u' \ L) ∪ (v' \ L)`!
      have hcompl_Mab : ∀ {u u' v v' : M.CoverAtom L},
          ({u, u'} : Finset _) = {u₁, u₂} → ({v, v'} : Finset _) = {v₁, v₂} → u ≠ u' → v ≠ v' →
          (Mab u v)ᶜ = (o.1 \ L) ∪ (u'.1 \ L) ∪ (v'.1 \ L) := by
        intro u u' v v' huu' hvv' hne_u hne_v
        have hu_mem : u ∈ A \ B := hA_eq_u.symm ▸ huu' ▸ Finset.mem_insert_self u {u'}
        have hu'_mem : u' ∈ A \ B := hA_eq_u.symm ▸ huu' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u')
        have hv_mem : v ∈ B \ A := hB_eq_v.symm ▸ hvv' ▸ Finset.mem_insert_self v {v'}
        have hv'_mem : v' ∈ B \ A := hB_eq_v.symm ▸ hvv' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
        have hM_eq : Mab u v = L ∪ u.1 ∪ v.1 := by
          unfold Mab liftCover; ext x; simp [Finset.mem_union, or_assoc, or_comm]
        ext x
        simp only [Finset.mem_compl, hM_eq, Finset.mem_union, Finset.mem_sdiff, not_or]
        constructor
        · rintro ⟨⟨hxL, hxu⟩, hxv⟩
          obtain ⟨P, hPx⟩ := hpart_E x hxL
          have hPin : P ∈ ({o, u₁, u₂, v₁, v₂} : Finset _) := huniv_5 ▸ Finset.mem_univ P
          have hP_ne_u : P ≠ u := fun h => hxu (h ▸ (Finset.mem_sdiff.mp hPx).1)
          have hP_ne_v : P ≠ v := fun h => hxv (h ▸ (Finset.mem_sdiff.mp hPx).1)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hPin
          rcases hPin with hP | hP | hP | hP | hP
          · rw [hP] at hPx; exact Or.inl (Or.inl (Finset.mem_sdiff.mp hPx))
          · rw [hP] at hPx hP_ne_u
            have : u₁ ∈ ({u, u'} : Finset _) := huu'.symm ▸ Finset.mem_insert_self u₁ {u₂}
            rcases Finset.mem_insert.mp this with h | h
            · exact (hP_ne_u h).elim
            · rw [Finset.mem_singleton.mp h] at hPx; exact Or.inl (Or.inr (Finset.mem_sdiff.mp hPx))
          · rw [hP] at hPx hP_ne_u
            have : u₂ ∈ ({u, u'} : Finset _) := huu'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
            rcases Finset.mem_insert.mp this with h | h
            · exact (hP_ne_u h).elim
            · rw [Finset.mem_singleton.mp h] at hPx; exact Or.inl (Or.inr (Finset.mem_sdiff.mp hPx))
          · rw [hP] at hPx hP_ne_v
            have : v₁ ∈ ({v, v'} : Finset _) := hvv'.symm ▸ Finset.mem_insert_self v₁ {v₂}
            rcases Finset.mem_insert.mp this with h | h
            · exact (hP_ne_v h).elim
            · rw [Finset.mem_singleton.mp h] at hPx; exact Or.inr (Finset.mem_sdiff.mp hPx)
          · rw [hP] at hPx hP_ne_v
            have : v₂ ∈ ({v, v'} : Finset _) := hvv'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
            rcases Finset.mem_insert.mp this with h | h
            · exact (hP_ne_v h).elim
            · rw [Finset.mem_singleton.mp h] at hPx; exact Or.inr (Finset.mem_sdiff.mp hPx)
        · rintro ((⟨hxo, hxL⟩ | ⟨hxu', hxL⟩) | ⟨hxv', hxL⟩)
          · have hou : o ≠ u := fun h => (Finset.mem_sdiff.mp hu_mem).2 (h ▸ hoB)
            have hov : o ≠ v := fun h => (Finset.mem_sdiff.mp hv_mem).2 (h ▸ hoA)
            refine ⟨⟨hxL, fun h => hxL (hdisj_atoms o u hou ▸ Finset.mem_inter.mpr ⟨hxo, h⟩)⟩,
              fun h => hxL (hdisj_atoms o v hov ▸ Finset.mem_inter.mpr ⟨hxo, h⟩)⟩
          · have huv' : u' ≠ v := fun h => (Finset.mem_sdiff.mp hv_mem).2 (h ▸ (Finset.mem_sdiff.mp hu'_mem).1)
            refine ⟨⟨hxL, fun h => hxL (hdisj_atoms u' u hne_u.symm ▸ Finset.mem_inter.mpr ⟨hxu', h⟩)⟩,
              fun h => hxL (hdisj_atoms u' v huv' ▸ Finset.mem_inter.mpr ⟨hxu', h⟩)⟩
          · have hvu : v' ≠ u := fun h => (Finset.mem_sdiff.mp hv'_mem).2 (h ▸ (Finset.mem_sdiff.mp hu_mem).1)
            refine ⟨⟨hxL, fun h => hxL (hdisj_atoms v' u hvu ▸ Finset.mem_inter.mpr ⟨hxv', h⟩)⟩,
              fun h => hxL (hdisj_atoms v' v hne_v.symm ▸ Finset.mem_inter.mpr ⟨hxv', h⟩)⟩
      -- Nonemptiness of `P.1 \ L` for every `P : CoverAtom L`, and subset memberships in `H'`, `K`, `H`:
      have hP_ne : ∀ P : M.CoverAtom L, (P.1 \ L).Nonempty := fun P => by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have := M.rk_mono hemp; have := ((M.mem_slice_iff).mp P.2).2.2.2; omega
      have hP_sdiff_H : ∀ P : M.CoverAtom L, P.1 \ L ⊆ H := fun P x hx => by
        by_contra hxH; exact (Finset.mem_sdiff.mp hx).2 (M.subset_cl Hᶜ (Finset.mem_compl.mpr hxH))
      have hH'_sub_P : ∀ P ∈ A, P.1 ⊆ H' := fun P hP => (Finset.mem_filter.mp hP).2
      have hK_sub_P : ∀ P ∈ B, P.1 ⊆ K := fun P hP => (Finset.mem_filter.mp hP).2
      have hv_not_H' : ∀ v ∈ B \ A, ∀ x ∈ v.1 \ L, x ∉ H' := fun v hv x hx hxH' => by
        have hPeq : M.cl (insert x L) = v.1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat ((M.mem_slice_iff).mp v.2).1
            (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 ((M.mem_slice_iff).mp v.2).2.1))
          (by rw [rk_cl_insert_eq_succ M hLf (Finset.mem_sdiff.mp hx).2, hLr]; have := ((M.mem_slice_iff).mp v.2).2.2.2; omega)
        have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hPeq ▸ M.cl_subset_of_isFlat hH'f (Finset.insert_subset hxH' hLinH')⟩
        exact (Finset.mem_sdiff.mp hv).2 hvA
      have hu_not_K : ∀ u ∈ A \ B, ∀ x ∈ u.1 \ L, x ∉ K := fun u hu x hx hxK => by
        have hPeq : M.cl (insert x L) = u.1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat ((M.mem_slice_iff).mp u.2).1
            (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 ((M.mem_slice_iff).mp u.2).2.1))
          (by rw [rk_cl_insert_eq_succ M hLf (Finset.mem_sdiff.mp hx).2, hLr]; have := ((M.mem_slice_iff).mp u.2).2.2.2; omega)
        have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hPeq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset hxK hL_sub_K)⟩
        exact (Finset.mem_sdiff.mp hu).2 huB
      -- Pick a `G₂`-neighbor `X ≠ H` of `Mab u₁ v₁`!
      have hM11_hyp := (hMab_prop u₁ hu1 v₁ hv1).1
      have hM11_4 : Mab u₁ v₁ ∈ M.flats.filter (fun F => M.rk F = 4) :=
        Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr ((mem_hypsAbove_iff M).mp hM11_hyp).1,
          ((mem_hypsAbove_iff M).mp hM11_hyp).2.1⟩
      obtain ⟨X, hX_nbhd, hX_ne_H⟩ : ∃ X ∈ g2Nbhd M (Mab u₁ v₁), X ≠ H := by
        have hdeg2' : 2 ≤ (g2Nbhd M (Mab u₁ v₁)).card := hdeg2
        obtain ⟨X₁, h1, X₂, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (g2Nbhd M (Mab u₁ v₁)).card)
        by_cases h1H : X₁ = H
        · exact ⟨X₂, h2, fun h => h12 (h1H.trans h.symm)⟩
        · exact ⟨X₁, h1, h1H⟩
      have hX_4 := (Finset.mem_filter.mp hX_nbhd).1
      have hXf := (M.mem_flats_iff).mp (Finset.mem_filter.mp hX_4).1
      have hXr := (Finset.mem_filter.mp hX_4).2
      have hC11_eq := hcompl_Mab (u := u₁) (u' := u₂) (v := v₁) (v' := v₂) rfl rfl hu12 hv12
      have hC11_in_X : (Mab u₁ v₁)ᶜ ⊆ X := (g2_adj_compl_subset M hM11_4 hX_nbhd).1
      have hC11_in_H : (Mab u₁ v₁)ᶜ ⊆ H := by
        rw [hC11_eq]; exact Finset.union_subset (Finset.union_subset (hP_sdiff_H o) (hP_sdiff_H u₂)) (hP_sdiff_H v₂)
      let Q₀ := M.cl (Mab u₁ v₁)ᶜ
      have hQ0_sub_HX : Q₀ ⊆ H ∩ X := M.cl_subset_of_isFlat (M.isFlat_inter hHf hXf)
        (Finset.subset_inter hC11_in_H hC11_in_X)
      have hHX_rk : M.rk (H ∩ X) ≤ 3 := by
        have hne_i : H ∩ X ≠ H := fun h => hX_ne_H (M.eq_of_subset_of_rk_eq hHf
          (h ▸ Finset.inter_subset_right) (by omega)).symm
        have := M.rk_lt_of_ssubset (M.isFlat_inter hHf hXf)
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_i⟩)
        omega
      -- Pick witness points `z₀ ∈ o \ L`, `x₂ ∈ u₂ \ L`, `y₂ ∈ v₂ \ L`:
      obtain ⟨z₀, hz₀⟩ := hP_ne o
      obtain ⟨x₂, hx₂⟩ := hP_ne u₂
      obtain ⟨y₂, hy₂⟩ := hP_ne v₂
      have hou2 : o ≠ u₂ := fun h => (Finset.mem_sdiff.mp hu2).2 (h ▸ hoB)
      have hov2 : o ≠ v₂ := fun h => (Finset.mem_sdiff.mp hv2).2 (h ▸ hoA)
      have hz0x2 : z₀ ≠ x₂ := fun h => (Finset.mem_sdiff.mp hz₀).2
        (hdisj_atoms o u₂ hou2 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz₀).1, h ▸ (Finset.mem_sdiff.mp hx₂).1⟩)
      have hz0y2 : z₀ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hz₀).2
        (hdisj_atoms o v₂ hov2 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz₀).1, h ▸ (Finset.mem_sdiff.mp hy₂).1⟩)
      have hQ0H'_ge2 : 2 ≤ M.rk (Q₀ ∩ H') := by
        have hsub : ({z₀, x₂} : Finset α) ⊆ Q₀ ∩ H' := Finset.insert_subset
          (Finset.mem_inter.mpr ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
            hH'_sub_P o hoA (Finset.mem_sdiff.mp hz₀).1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
            ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx₂)),
             hH'_sub_P u₂ (Finset.mem_sdiff.mp hu2).1 (Finset.mem_sdiff.mp hx₂).1⟩))
        have := M.rk_mono hsub; rwa [simple_rk_pair M hS hz0x2] at this
      have hQ0K_ge2 : 2 ≤ M.rk (Q₀ ∩ K) := by
        have hsub : ({z₀, y₂} : Finset α) ⊆ Q₀ ∩ K := Finset.insert_subset
          (Finset.mem_inter.mpr ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
            hK_sub_P o hoB (Finset.mem_sdiff.mp hz₀).1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
            ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_right _ hy₂),
             hK_sub_P v₂ (Finset.mem_sdiff.mp hv2).1 (Finset.mem_sdiff.mp hy₂).1⟩))
        have := M.rk_mono hsub; rwa [simple_rk_pair M hS hz0y2] at this
      have hy2_in_Q0 : y₂ ∈ Q₀ := M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_right _ hy₂)
      have hx2_in_Q0 : x₂ ∈ Q₀ := M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx₂))
      have hy2_not_H' : y₂ ∉ H' := hv_not_H' v₂ hv2 y₂ hy₂
      have hx2_not_K : x₂ ∉ K := hu_not_K u₂ hu2 x₂ hx₂
      have hQ0f : M.IsFlat Q₀ := M.isFlat_cl _
      have hKf : M.IsFlat K := M.isFlat_cl _
      have hQ0_rk : M.rk Q₀ = 3 := by
        have hle3 : M.rk Q₀ ≤ 3 := le_trans (M.rk_mono hQ0_sub_HX) hHX_rk
        have hlt := M.isFlat_inter hQ0f hH'f y₂ (fun h => hy2_not_H' (Finset.mem_inter.mp h).2)
        have hge3 : 3 ≤ M.rk Q₀ := by
          have := M.rk_mono (Finset.insert_subset hy2_in_Q0 (Finset.inter_subset_left : Q₀ ∩ H' ⊆ Q₀)); omega
        omega
      have hQ0H'_rk : M.rk (Q₀ ∩ H') = 2 := by
        have hlt := M.isFlat_inter hQ0f hH'f y₂ (fun h => hy2_not_H' (Finset.mem_inter.mp h).2)
        have hle := M.rk_mono (Finset.insert_subset hy2_in_Q0 (Finset.inter_subset_left : Q₀ ∩ H' ⊆ Q₀)); omega
      have hQ0K_rk : M.rk (Q₀ ∩ K) = 2 := by
        have hlt := M.isFlat_inter hQ0f hKf x₂ (fun h => hx2_not_K (Finset.mem_inter.mp h).2)
        have hle := M.rk_mono (Finset.insert_subset hx2_in_Q0 (Finset.inter_subset_left : Q₀ ∩ K ⊆ Q₀)); omega
      -- `Q₀ ∩ L = ∅`!
      have hQ0L_disj : Q₀ ∩ L = ∅ := by
        by_contra hne_emp
        obtain ⟨r, hr_in⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
        have hrQ := (Finset.mem_inter.mp hr_in).1; have hrL := (Finset.mem_inter.mp hr_in).2
        have hrz0 : r ≠ z₀ := fun h => (Finset.mem_sdiff.mp hz₀).2 (h ▸ hrL)
        have hcl_rz0_sub : M.cl ({r, z₀} : Finset α) ⊆ o.1 := M.cl_subset_of_isFlat ((M.mem_slice_iff).mp o.2).1
          (Finset.insert_subset (((M.mem_slice_iff).mp o.2).2.1 hrL) (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hz₀).1))
        have hx2_not_o : x₂ ∉ o.1 := fun h => (Finset.mem_sdiff.mp hx₂).2
          (hdisj_atoms o u₂ hou2 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hx₂).1⟩)
        have hlt := M.isFlat_cl ({r, z₀} : Finset α) x₂ (fun h => hx2_not_o (hcl_rz0_sub h))
        rw [M.rk_cl, simple_rk_pair M hS hrz0] at hlt
        have hsub : insert x₂ (M.cl ({r, z₀} : Finset α)) ⊆ Q₀ ∩ H' := Finset.insert_subset
          (Finset.mem_inter.mpr ⟨hx2_in_Q0, hH'_sub_P u₂ (Finset.mem_sdiff.mp hu2).1 (Finset.mem_sdiff.mp hx₂).1⟩)
          (M.cl_subset_of_isFlat (M.isFlat_inter (M.isFlat_cl _) hH'f)
            (Finset.insert_subset (Finset.mem_inter.mpr ⟨hrQ, hLinH' hrL⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
                ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
                 hH'_sub_P o hoA (Finset.mem_sdiff.mp hz₀).1⟩))))
        have := M.rk_mono hsub; omega
      -- Let `P := X ∩ Mab u₁ v₁` (rank 3). Inside `X`, `rk(P ∩ Q₀) ≥ 2`, forcing points `x₁ ∈ u₁ \ L ∩ Q₀` and `y₁ ∈ v₁ \ L ∩ Q₀`!
      let P := Mab u₁ v₁ ∩ X
      have hPrk : M.rk P = 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hX_nbhd).2.2).1).2
      have hPQ0_ge2 : 2 ≤ M.rk (P ∩ Q₀) := by
        have hQ0_eq_HX : Q₀ = H ∩ X :=
          M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hQ0_sub_HX (by have := M.rk_mono hQ0_sub_HX; omega)
        have hPQ0_eq_PH : P ∩ Q₀ = P ∩ H := by
          rw [hQ0_eq_HX]; ext t; simp only [Finset.mem_inter, P]
          exact ⟨fun ⟨⟨htM, htX⟩, htH, _⟩ => ⟨⟨htM, htX⟩, htH⟩,
            fun ⟨⟨htM, htX⟩, htH⟩ => ⟨⟨htM, htX⟩, htH, htX⟩⟩
        have hL_not_sub_P : ¬ (L ⊆ P) := by
          intro hLP
          have hLX : L ⊆ X := hLP.trans Finset.inter_subset_right
          have hQ0X : Q₀ ⊆ X := hQ0_sub_HX.trans Finset.inter_subset_right
          have ho_sub_X : o.1 ⊆ X := by
            have hPeq : M.cl (insert z₀ L) = o.1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
              (M.cl_subset_of_isFlat ((M.mem_slice_iff).mp o.2).1
                (Finset.insert_subset (Finset.mem_sdiff.mp hz₀).1 ((M.mem_slice_iff).mp o.2).2.1))
              (by rw [rk_cl_insert_eq_succ M hLf (Finset.mem_sdiff.mp hz₀).2, hLr]; have := ((M.mem_slice_iff).mp o.2).2.2.2; omega)
            rw [← hPeq]
            exact M.cl_subset_of_isFlat hXf (Finset.insert_subset
              (hQ0X (M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)))) hLX)
          have hx2_not_o : x₂ ∉ o.1 := fun h => (Finset.mem_sdiff.mp hx₂).2
            (hdisj_atoms o u₂ hou2 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hx₂).1⟩)
          have hlt := ((M.mem_slice_iff).mp o.2).1 x₂ hx2_not_o
          have ho_rk3 : M.rk o.1 = 3 := by have := ((M.mem_slice_iff).mp o.2).2.2.2; omega
          have hsub_XH' : insert x₂ o.1 ⊆ X ∩ H' := Finset.insert_subset
            (Finset.mem_inter.mpr ⟨hQ0X hx2_in_Q0, hH'_sub_P u₂ (Finset.mem_sdiff.mp hu2).1 (Finset.mem_sdiff.mp hx₂).1⟩)
            (Finset.subset_inter ho_sub_X (hH'_sub_P o hoA))
          have hXH'_rk4 : M.rk (X ∩ H') = 4 := by
            have h1 := M.rk_mono hsub_XH'
            have h2 : M.rk (X ∩ H') ≤ 4 := hXr ▸ M.rk_mono Finset.inter_subset_left
            omega
          have hX_eq_H' : X = H' :=
            (M.eq_of_subset_of_rk_eq (M.isFlat_inter hXf hH'f) Finset.inter_subset_left (by omega)).symm.trans
              (M.eq_of_subset_of_rk_eq (M.isFlat_inter hXf hH'f) Finset.inter_subset_right (by omega))
          exact hy2_not_H' (hX_eq_H' ▸ hQ0X hy2_in_Q0)
        have hPL_le1 : M.rk (P ∩ L) ≤ 1 := by
          have hne : P ∩ L ≠ L := fun h => hL_not_sub_P (h ▸ Finset.inter_subset_left)
          have hPf : M.IsFlat P := M.isFlat_inter ((mem_hypsAbove_iff M).mp hM11_hyp).1 hXf
          have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hPf hLf)
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩)
          omega
        have hP_union : (P ∩ H) ∪ (P ∩ L) = P := by
          have hM_eq : Mab u₁ v₁ = L ∪ u₁.1 ∪ v₁.1 := by
            unfold Mab liftCover; ext t; simp [Finset.mem_union, or_assoc, or_comm]
          ext t; simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨htP, _⟩ | ⟨htP, _⟩) <;> exact htP
          · intro htP
            by_cases htL : t ∈ L
            · exact Or.inr ⟨htP, htL⟩
            · left; refine ⟨htP, ?_⟩
              have htM : t ∈ Mab u₁ v₁ := (Finset.mem_inter.mp htP).1
              rw [hM_eq] at htM
              rcases Finset.mem_union.mp htM with h1 | hv
              · rcases Finset.mem_union.mp h1 with hL | hu
                · exact (htL hL).elim
                · exact hP_sdiff_H u₁ (Finset.mem_sdiff.mpr ⟨hu, htL⟩)
              · exact hP_sdiff_H v₁ (Finset.mem_sdiff.mpr ⟨hv, htL⟩)
        have hsubm := M.rk_submod (P ∩ H) (P ∩ L)
        rw [hP_union, hPrk] at hsubm
        rw [hPQ0_eq_PH]; omega
      have hPQ0_sub : P ∩ Q₀ ⊆ (u₁.1 \ L) ∪ (v₁.1 \ L) := fun w hw => by
        have hwM : w ∈ Mab u₁ v₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1
        have hwQ : w ∈ Q₀ := (Finset.mem_inter.mp hw).2
        have hwnotL : w ∉ L := fun h => Finset.notMem_empty w (hQ0L_disj ▸ Finset.mem_inter.mpr ⟨hwQ, h⟩)
        have hM_eq : Mab u₁ v₁ = L ∪ u₁.1 ∪ v₁.1 := by
          unfold Mab liftCover; ext t; simp [Finset.mem_union, or_assoc, or_comm]
        rw [hM_eq] at hwM
        rcases Finset.mem_union.mp hwM with h1 | hv
        · rcases Finset.mem_union.mp h1 with hL | hu
          · exact (hwnotL hL).elim
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hwnotL⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hwnotL⟩)
      have hx1_ex : ∃ x₁ ∈ u₁.1 \ L, x₁ ∈ Q₀ := by
        by_contra hnone; push Not at hnone
        have hsubK : P ∩ Q₀ ⊆ v₁.1 ∩ (Q₀ ∩ K) := fun w hw => by
          rcases Finset.mem_union.mp (hPQ0_sub hw) with hu | hv
          · exact (hnone w hu (Finset.mem_inter.mp hw).2).elim
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1,
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hK_sub_P v₁ (Finset.mem_sdiff.mp hv1).1 (Finset.mem_sdiff.mp hv).1⟩⟩
        have hsub2 : P ∩ Q₀ ⊆ Q₀ ∩ K := hsubK.trans Finset.inter_subset_right
        have hcl_eq : M.cl (P ∩ Q₀) = Q₀ ∩ K := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_inter (M.isFlat_cl _) (M.isFlat_cl _)) hsub2)
          (by rw [M.rk_cl]; have := M.rk_mono hsub2; omega)
        have hcl_in_v1 : Q₀ ∩ K ⊆ v₁.1 := hcl_eq ▸ M.cl_subset_of_isFlat ((M.mem_slice_iff).mp v₁.2).1
          (hsubK.trans Finset.inter_subset_left)
        have hz0_in_v1 : z₀ ∈ v₁.1 := hcl_in_v1 (Finset.mem_inter.mpr
          ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
           hK_sub_P o hoB (Finset.mem_sdiff.mp hz₀).1⟩)
        have hov1 : o ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv1).2 (h ▸ hoA)
        exact (Finset.mem_sdiff.mp hz₀).2 (hdisj_atoms o v₁ hov1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz₀).1, hz0_in_v1⟩)
      have hy1_ex : ∃ y₁ ∈ v₁.1 \ L, y₁ ∈ Q₀ := by
        by_contra hnone; push Not at hnone
        have hsubH' : P ∩ Q₀ ⊆ u₁.1 ∩ (Q₀ ∩ H') := fun w hw => by
          rcases Finset.mem_union.mp (hPQ0_sub hw) with hu | hv
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hH'_sub_P u₁ (Finset.mem_sdiff.mp hu1).1 (Finset.mem_sdiff.mp hu).1⟩⟩
          · exact (hnone w hv (Finset.mem_inter.mp hw).2).elim
        have hsub2 : P ∩ Q₀ ⊆ Q₀ ∩ H' := hsubH'.trans Finset.inter_subset_right
        have hcl_eq : M.cl (P ∩ Q₀) = Q₀ ∩ H' := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_inter (M.isFlat_cl _) hH'f) hsub2)
          (by rw [M.rk_cl]; have := M.rk_mono hsub2; omega)
        have hcl_in_u1 : Q₀ ∩ H' ⊆ u₁.1 := hcl_eq ▸ M.cl_subset_of_isFlat ((M.mem_slice_iff).mp u₁.2).1
          (hsubH'.trans Finset.inter_subset_left)
        have hz0_in_u1 : z₀ ∈ u₁.1 := hcl_in_u1 (Finset.mem_inter.mpr
          ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
           hH'_sub_P o hoA (Finset.mem_sdiff.mp hz₀).1⟩)
        have hou1 : o ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu1).2 (h ▸ hoB)
        exact (Finset.mem_sdiff.mp hz₀).2 (hdisj_atoms o u₁ hou1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz₀).1, hz0_in_u1⟩)
      obtain ⟨x₁, hx₁, hx₁Q⟩ := hx1_ex
      obtain ⟨y₁, hy₁, hy₁Q⟩ := hy1_ex
      -- Connectedness gives `w ∈ ((u₁ \ L) ∪ (v₁ \ L)) \ Q₀` (since `rk L + rk Q₀ = 5` cannot cover `univ`!)
      have hw_ex : ∃ w ∈ (u₁.1 \ L) ∪ (v₁.1 \ L), w ∉ Q₀ := by
        by_contra hnone; push Not at hnone
        have hcovLQ : L ∪ Q₀ = Finset.univ := by
          ext t; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases htL : t ∈ L
          · exact Or.inl htL
          · right
            by_cases htM : t ∈ Mab u₁ v₁
            · have hM_eq : Mab u₁ v₁ = L ∪ u₁.1 ∪ v₁.1 := by
                unfold Mab liftCover; ext s; simp [Finset.mem_union, or_assoc, or_comm]
              rw [hM_eq] at htM
              rcases Finset.mem_union.mp htM with h1 | hv
              · rcases Finset.mem_union.mp h1 with hL | hu
                · exact (htL hL).elim
                · exact hnone t (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, htL⟩))
              · exact hnone t (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, htL⟩))
            · exact M.subset_cl _ (Finset.mem_compl.mpr htM)
        exact no_two_rk_le3_cover M hr hconn hntp hLf (M.isFlat_cl _) (by omega) (by change M.rk Q₀ ≤ 3; omega) hcovLQ
      obtain ⟨w, hw_in, hwnotQ⟩ := hw_ex
      -- Helper: if `rk(Mab u v)ᶜ = 4`, then `g2Deg M (Mab u v) ≤ 1` (unique hyperplane `cl(Mᶜ)`)!
      have hdeg_le1_of_compl4 : ∀ u ∈ A \ B, ∀ v ∈ B \ A, M.rk (Mab u v)ᶜ = 4 → g2Deg M (Mab u v) ≤ 1 := by
        intro u hu v hv hr4
        have hMh := (hMab_prop u hu v hv).1
        have hM4 : Mab u v ∈ M.flats.filter (fun F => M.rk F = 4) :=
          Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr ((mem_hypsAbove_iff M).mp hMh).1,
            ((mem_hypsAbove_iff M).mp hMh).2.1⟩
        have hsub_sing : g2Nbhd M (Mab u v) ⊆ {M.cl (Mab u v)ᶜ} := fun Y hY => by
          have hy4 := Finset.mem_filter.mp (Finset.mem_filter.mp hY).1
          have hsubY := (g2_adj_compl_subset M hM4 hY).2
          exact Finset.mem_singleton.mpr (M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsubY
            (by rw [M.rk_cl, hr4, hy4.2])).symm
        have := Finset.card_le_card hsub_sing; rwa [Finset.card_singleton] at this
      rcases Finset.mem_union.mp hw_in with hw_u | hw_v
      · -- Case `w ∈ u₁ \ L \ Q₀`: `rk(o \ L ∪ u₁ \ L) ≥ 3` inside `H'`, forcing `rk(Mab u₂ v₁)ᶜ = rk(Mab u₂ v₂)ᶜ = 4`!
        left
        have hou1 : o ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu1).2 (h ▸ hoB)
        have hz0x1 : z₀ ≠ x₁ := fun h => (Finset.mem_sdiff.mp hz₀).2
          (hdisj_atoms o u₁ hou1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz₀).1, h ▸ (Finset.mem_sdiff.mp hx₁).1⟩)
        have hcl_zx1 : M.cl ({z₀, x₁} : Finset α) = Q₀ ∩ H' := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_inter (M.isFlat_cl _) hH'f)
            (Finset.insert_subset (Finset.mem_inter.mpr
              ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
               hH'_sub_P o hoA (Finset.mem_sdiff.mp hz₀).1⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
                ⟨hx₁Q, hH'_sub_P u₁ (Finset.mem_sdiff.mp hu1).1 (Finset.mem_sdiff.mp hx₁).1⟩))))
          (by rw [M.rk_cl, simple_rk_pair M hS hz0x1, hQ0H'_rk])
        have hr3_ou1 : 3 ≤ M.rk ((o.1 \ L) ∪ (u₁.1 \ L)) := by
          have hwnot : w ∉ M.cl ({z₀, x₁} : Finset α) := fun h => hwnotQ (Finset.mem_inter.mp (hcl_zx1 ▸ h)).1
          have hlt := M.isFlat_cl ({z₀, x₁} : Finset α) w hwnot
          rw [M.rk_cl, simple_rk_pair M hS hz0x1] at hlt
          have hsub_cl : insert w (M.cl ({z₀, x₁} : Finset α)) ⊆ M.cl ((o.1 \ L) ∪ (u₁.1 \ L)) :=
            Finset.insert_subset (M.subset_cl _ (Finset.mem_union_right _ hw_u))
              (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
                (M.subset_cl _ (Finset.mem_union_left _ hz₀))
                (Finset.singleton_subset_iff.mpr (M.subset_cl _ (Finset.mem_union_right _ hx₁)))))
          have := M.rk_mono hsub_cl; rw [M.rk_cl] at this; omega
        have hstep_v : ∀ (v v' : M.CoverAtom L), v ∈ B \ A → v' ∈ B \ A → v ≠ v' →
            ({v, v'} : Finset _) = {v₁, v₂} → g2Deg M (Mab u₂ v) ≤ 1 := by
          intro v v' hv hv' hvv' hpair
          obtain ⟨y, hy⟩ := hP_ne v'
          have hynotH' : y ∉ H' := hv_not_H' v' hv' y hy
          have hC_eq := hcompl_Mab (u := u₂) (u' := u₁) (v := v) (v' := v')
            (by rw [Finset.pair_comm]) hpair hu12.symm hvv'
          have hC_in_H : (Mab u₂ v)ᶜ ⊆ H := by
            rw [hC_eq]; exact Finset.union_subset (Finset.union_subset (hP_sdiff_H o) (hP_sdiff_H u₁)) (hP_sdiff_H v')
          have hle4 : M.rk (Mab u₂ v)ᶜ ≤ 4 := hHr ▸ M.rk_mono hC_in_H
          have hou1_in_H' : (o.1 \ L) ∪ (u₁.1 \ L) ⊆ H' := Finset.union_subset
            ((Finset.sdiff_subset).trans (hH'_sub_P o hoA))
            ((Finset.sdiff_subset).trans (hH'_sub_P u₁ (Finset.mem_sdiff.mp hu1).1))
          have hynotcl : y ∉ M.cl ((o.1 \ L) ∪ (u₁.1 \ L)) := fun h => hynotH' (M.cl_subset_of_isFlat hH'f hou1_in_H' h)
          have hlt := M.isFlat_cl ((o.1 \ L) ∪ (u₁.1 \ L)) y hynotcl
          rw [M.rk_cl] at hlt
          have hsub_ou : (o.1 \ L) ∪ (u₁.1 \ L) ⊆ (Mab u₂ v)ᶜ := by
            rw [hC_eq]; exact Finset.subset_union_left
          have hsub_cl : insert y (M.cl ((o.1 \ L) ∪ (u₁.1 \ L))) ⊆ M.cl (Mab u₂ v)ᶜ :=
            Finset.insert_subset (M.subset_cl _ (hC_eq.symm ▸ Finset.mem_union_right _ hy))
              (M.cl_subset_of_isFlat (M.isFlat_cl _) (hsub_ou.trans (M.subset_cl _)))
          have := M.rk_mono hsub_cl; rw [M.rk_cl] at this
          exact hdeg_le1_of_compl4 u₂ hu2 v hv (by omega)
        exact ⟨hstep_v v₁ v₂ hv1 hv2 hv12 rfl, hstep_v v₂ v₁ hv2 hv1 hv12.symm (Finset.pair_comm v₂ v₁)⟩
      · -- Case `w ∈ v₁ \ L \ Q₀`: symmetric using `K`, forcing `g2Deg (Mab u₁ v₂) ≤ 1 ∧ g2Deg (Mab u₂ v₂) ≤ 1`!
        right
        have hov1 : o ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv1).2 (h ▸ hoA)
        have hz0y1 : z₀ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hz₀).2
          (hdisj_atoms o v₁ hov1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz₀).1, h ▸ (Finset.mem_sdiff.mp hy₁).1⟩)
        have hcl_zy1 : M.cl ({z₀, y₁} : Finset α) = Q₀ ∩ K := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_inter (M.isFlat_cl _) (M.isFlat_cl _))
            (Finset.insert_subset (Finset.mem_inter.mpr
              ⟨M.subset_cl _ (hC11_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz₀)),
               hK_sub_P o hoB (Finset.mem_sdiff.mp hz₀).1⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
                ⟨hy₁Q, hK_sub_P v₁ (Finset.mem_sdiff.mp hv1).1 (Finset.mem_sdiff.mp hy₁).1⟩))))
          (by rw [M.rk_cl, simple_rk_pair M hS hz0y1, hQ0K_rk])
        have hr3_ov1 : 3 ≤ M.rk ((o.1 \ L) ∪ (v₁.1 \ L)) := by
          have hwnot : w ∉ M.cl ({z₀, y₁} : Finset α) := fun h => hwnotQ (Finset.mem_inter.mp (hcl_zy1 ▸ h)).1
          have hlt := M.isFlat_cl ({z₀, y₁} : Finset α) w hwnot
          rw [M.rk_cl, simple_rk_pair M hS hz0y1] at hlt
          have hsub_cl : insert w (M.cl ({z₀, y₁} : Finset α)) ⊆ M.cl ((o.1 \ L) ∪ (v₁.1 \ L)) :=
            Finset.insert_subset (M.subset_cl _ (Finset.mem_union_right _ hw_v))
              (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
                (M.subset_cl _ (Finset.mem_union_left _ hz₀))
                (Finset.singleton_subset_iff.mpr (M.subset_cl _ (Finset.mem_union_right _ hy₁)))))
          have := M.rk_mono hsub_cl; rw [M.rk_cl] at this; omega
        have hstep_u : ∀ (u u' : M.CoverAtom L), u ∈ A \ B → u' ∈ A \ B → u ≠ u' →
            ({u, u'} : Finset _) = {u₁, u₂} → g2Deg M (Mab u v₂) ≤ 1 := by
          intro u u' hu hu' huu' hpair
          obtain ⟨x, hx⟩ := hP_ne u'
          have hxnotK : x ∉ K := hu_not_K u' hu' x hx
          have hC_eq := hcompl_Mab (u := u) (u' := u') (v := v₂) (v' := v₁)
            hpair (by rw [Finset.pair_comm]) huu' hv12.symm
          have hC_in_H : (Mab u v₂)ᶜ ⊆ H := by
            rw [hC_eq]; exact Finset.union_subset (Finset.union_subset (hP_sdiff_H o) (hP_sdiff_H u')) (hP_sdiff_H v₁)
          have hle4 : M.rk (Mab u v₂)ᶜ ≤ 4 := hHr ▸ M.rk_mono hC_in_H
          have hov1_in_K : (o.1 \ L) ∪ (v₁.1 \ L) ⊆ K := Finset.union_subset
            ((Finset.sdiff_subset).trans (hK_sub_P o hoB))
            ((Finset.sdiff_subset).trans (hK_sub_P v₁ (Finset.mem_sdiff.mp hv1).1))
          have hxnotcl : x ∉ M.cl ((o.1 \ L) ∪ (v₁.1 \ L)) := fun h => hxnotK (M.cl_subset_of_isFlat (M.isFlat_cl _) hov1_in_K h)
          have hlt := M.isFlat_cl ((o.1 \ L) ∪ (v₁.1 \ L)) x hxnotcl
          rw [M.rk_cl] at hlt
          have hsub_ov : (o.1 \ L) ∪ (v₁.1 \ L) ⊆ (Mab u v₂)ᶜ := by
            rw [hC_eq]
            exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
          have hsub_cl : insert x (M.cl ((o.1 \ L) ∪ (v₁.1 \ L))) ⊆ M.cl (Mab u v₂)ᶜ :=
            Finset.insert_subset (M.subset_cl _ (hC_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
              (M.cl_subset_of_isFlat (M.isFlat_cl _) (hsub_ov.trans (M.subset_cl _)))
          have := M.rk_mono hsub_cl; rw [M.rk_cl] at this
          exact hdeg_le1_of_compl4 u hu v₂ hv2 (by omega)
        exact ⟨hstep_u u₁ u₂ hu1 hu2 hu12 rfl, hstep_u u₂ u₁ hu2 hu1 hu12.symm (Finset.pair_comm u₂ u₁)⟩
    -- Conclude `2 ≤ (credSet M H).card` from the 4 cross-hyperplanes `Mab a₁ b₁, Mab a₁ b₂, Mab a₂ b₁, Mab a₂ b₂`!
    have hmem_cred : ∀ a ∈ A \ B, ∀ b ∈ B \ A, g2Deg M (Mab a b) ≤ 1 → Mab a b ∈ credSet M H := by
      intro a ha b hb hdeg
      obtain ⟨hMh, _, _, hexcl⟩ := hMab_prop a ha b hb
      exact Finset.mem_filter.mpr ⟨hMh, hdeg, hexcl⟩
    by_cases h11 : 2 ≤ g2Deg M (Mab a₁ b₁)
    · rcases hdeg_ge2_yields_two a₁ a₂ b₁ b₂ ha1_s ha2_s ha12 hb1_s hb2_s hb12 h11 with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · have hneM : Mab a₂ b₁ ≠ Mab a₂ b₂ := fun h => hb12 (hMab_inj a₂ ha2_s b₁ hb1_s a₂ ha2_s b₂ hb2_s h).2
        have hsub : ({Mab a₂ b₁, Mab a₂ b₂} : Finset (Finset α)) ⊆ credSet M H :=
          Finset.insert_subset (hmem_cred a₂ ha2_s b₁ hb1_s d1) (Finset.singleton_subset_iff.mpr (hmem_cred a₂ ha2_s b₂ hb2_s d2))
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hneM] at this
      · have hneM : Mab a₁ b₂ ≠ Mab a₂ b₂ := fun h => ha12 (hMab_inj a₁ ha1_s b₂ hb2_s a₂ ha2_s b₂ hb2_s h).1
        have hsub : ({Mab a₁ b₂, Mab a₂ b₂} : Finset (Finset α)) ⊆ credSet M H :=
          Finset.insert_subset (hmem_cred a₁ ha1_s b₂ hb2_s d1) (Finset.singleton_subset_iff.mpr (hmem_cred a₂ ha2_s b₂ hb2_s d2))
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hneM] at this
    · by_cases h12' : 2 ≤ g2Deg M (Mab a₁ b₂)
      · rcases hdeg_ge2_yields_two a₁ a₂ b₂ b₁ ha1_s ha2_s ha12 hb2_s hb1_s hb12.symm h12' with ⟨d1, d2⟩ | ⟨d1, d2⟩
        · have hneM : Mab a₂ b₂ ≠ Mab a₂ b₁ := fun h => hb12.symm (hMab_inj a₂ ha2_s b₂ hb2_s a₂ ha2_s b₁ hb1_s h).2
          have hsub : ({Mab a₂ b₂, Mab a₂ b₁} : Finset (Finset α)) ⊆ credSet M H :=
            Finset.insert_subset (hmem_cred a₂ ha2_s b₂ hb2_s d1) (Finset.singleton_subset_iff.mpr (hmem_cred a₂ ha2_s b₁ hb1_s d2))
          have := Finset.card_le_card hsub; rwa [Finset.card_pair hneM] at this
        · have hneM : Mab a₁ b₁ ≠ Mab a₂ b₁ := fun h => ha12 (hMab_inj a₁ ha1_s b₁ hb1_s a₂ ha2_s b₁ hb1_s h).1
          have hsub : ({Mab a₁ b₁, Mab a₂ b₁} : Finset (Finset α)) ⊆ credSet M H :=
            Finset.insert_subset (hmem_cred a₁ ha1_s b₁ hb1_s d1) (Finset.singleton_subset_iff.mpr (hmem_cred a₂ ha2_s b₁ hb1_s d2))
          have := Finset.card_le_card hsub; rwa [Finset.card_pair hneM] at this
      · have hneM : Mab a₁ b₁ ≠ Mab a₁ b₂ := fun h => hb12 (hMab_inj a₁ ha1_s b₁ hb1_s a₁ ha1_s b₂ hb2_s h).2
        have hsub : ({Mab a₁ b₁, Mab a₁ b₂} : Finset (Finset α)) ⊆ credSet M H :=
          Finset.insert_subset (hmem_cred a₁ ha1_s b₁ hb1_s (by omega))
            (Finset.singleton_subset_iff.mpr (hmem_cred a₁ ha1_s b₂ hb2_s (by omega)))
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hneM] at this

/-! ### 3. Lemma 5.2(3): Rigidity when `|𝒯₂(M)| = 3` and Some `H₁ ∈ 𝒯₂^{≥4}` Has `L_{H₁} ∈ 𝒰₄(M)` -/

lemma lemma52_part3 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    (hconn : M.IsConnected) (hntp : ¬ M.IsTwoPlaneUnion)
    {H₁ H₂ H₃ : Finset α} (h1 : H₁ ∈ t2Ge4Set M) (h2 : H₂ ∈ t2Set M) (h3 : H₃ ∈ t2Set M)
    (h12 : H₁ ≠ H₂) (h13 : H₁ ≠ H₃) (h23 : H₂ ≠ H₃)
    (hU4 : M.cl H₁ᶜ ∈ u4Set M) :
    ((planesAbove M (M.cl H₂ᶜ)).card = 5 ∧ (hypsAbove M (M.cl H₂ᶜ)).card = 6) ∨
      8 ≤ (hypsAbove M (M.cl H₂ᶜ)).card := by
  have h1t2 := (Finset.mem_filter.mp h1).1
  have h1deg : 4 ≤ g2Deg M H₁ := (Finset.mem_filter.mp h1).2
  have h1f := (M.mem_flats_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1t2).1).1
  have h1r := (Finset.mem_filter.mp (Finset.mem_filter.mp h1t2).1).2
  have h2f := (M.mem_flats_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have h2r := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  have h3f := (M.mem_flats_iff).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).1
  have h3r := (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2
  obtain ⟨_, h51_2, h51_3, _, _⟩ := lemma51_structure M hS hr hconn hntp
  set L₁ := M.cl H₁ᶜ; set L₂ := M.cl H₂ᶜ; set L₃ := M.cl H₃ᶜ
  have hrL1 : M.rk L₁ = 2 := (h51_2 H₁ h1t2).1
  have hrL2 : M.rk L₂ = 2 := (h51_2 H₂ h2).1
  have hrL3 : M.rk L₃ = 2 := (h51_2 H₃ h3).1
  obtain ⟨hU12, hdisj12, hL1_H2, hL2_H1, _⟩ := h51_3 H₁ h1t2 H₂ h2 h12
  obtain ⟨hU13, hdisj13, hL1_H3, hL3_H1, _⟩ := h51_3 H₁ h1t2 H₃ h3 h13
  obtain ⟨hU23, hdisj23, hL2_H3, hL3_H2, _⟩ := h51_3 H₂ h2 H₃ h3 h23
  -- `H₃ = cl(L₁ ∪ L₂)`, `H₂ = cl(L₁ ∪ L₃)`, `H₁ = cl(L₂ ∪ L₃)`.
  have hH3_eq : M.cl (L₁ ∪ L₂) = H₃ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
    (M.cl_subset_of_isFlat h3f (Finset.union_subset hL1_H3 hL2_H3)) (by rw [M.rk_cl, hU12, h3r])
  have hH2_eq : M.cl (L₁ ∪ L₃) = H₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
    (M.cl_subset_of_isFlat h2f (Finset.union_subset hL1_H2 hL3_H2)) (by rw [M.rk_cl, hU13, h2r])
  have hH1_eq : M.cl (L₂ ∪ L₃) = H₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
    (M.cl_subset_of_isFlat h1f (Finset.union_subset hL2_H1 hL3_H1)) (by rw [M.rk_cl, hU23, h1r])
  -- In `N₁ = si(M / L₁) ≅ U_{3, 4}`, `A₁ = H₂ / L₁` and `B₁ = H₃ / L₁` are disjoint 2-lines covering `univ`!
  let hL1f : M.IsFlat L₁ := M.isFlat_cl H₁ᶜ
  let N₁ := M.contractFlat hL1f
  obtain ⟨hN1S, hN1r, hW1_1, hW2_1, _, _⟩ := contractFlat_line_stats M hS hr hL1f hrL1
  let A₁ := M.flatToCover L₁ H₂
  let B₁ := M.flatToCover L₁ H₃
  have hcov23 : H₂ ∪ H₃ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ H₂
    · exact Or.inl hx
    · exact Or.inr (hL2_H3 (M.subset_cl H₂ᶜ (Finset.mem_compl.mpr hx)))
  have hAB1_cov : A₁ ∪ B₁ = Finset.univ := by
    ext P; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hPsl := (M.mem_slice_iff).mp P.2
    have hnot : ¬ (P.1 ⊆ L₁) := fun hs => by have := M.rk_mono hs; omega
    obtain ⟨x, hxP, hxnot⟩ := Finset.not_subset.mp hnot
    have hPeq : M.cl (insert x L₁) = P.1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hPsl.1 (Finset.insert_subset hxP hPsl.2.1))
      (by rw [rk_cl_insert_eq_succ M hL1f hxnot, hrL1]; omega)
    rcases Finset.mem_union.mp (hcov23 ▸ Finset.mem_univ x) with hx2 | hx3
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq ▸ M.cl_subset_of_isFlat h2f (Finset.insert_subset hx2 hL1_H2)⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq ▸ M.cl_subset_of_isFlat h3f (Finset.insert_subset hx3 hL1_H3)⟩
  have hA1f := M.isFlat_flatToCover_of_isFlat hL1f h2f hL1_H2
  have hB1f := M.isFlat_flatToCover_of_isFlat hL1f h3f hL1_H3
  have hA1r : N₁.rk A₁ = 2 := by
    have hA1_lift : M.liftCover L₁ A₁ = H₂ := M.liftCover_flatToCover hL1f h2f hL1_H2
    simp [N₁, contractFlat_rk, hA1_lift, h2r, hrL1]
  have hB1r : N₁.rk B₁ = 2 := by
    have hB1_lift : M.liftCover L₁ B₁ = H₃ := M.liftCover_flatToCover hL1f h3f hL1_H3
    simp [N₁, contractFlat_rk, hB1_lift, h3r, hrL1]
  have hAB1ne : A₁ ≠ B₁ := fun h => h23 (by
    have := congrArg (M.liftCover L₁) h
    rwa [M.liftCover_flatToCover hL1f h2f hL1_H2, M.liftCover_flatToCover hL1f h3f hL1_H3] at this)
  obtain ⟨hAB1_le1, _, hb1_eq, _, _⟩ := rank3_two_covering_lines N₁ hN1S hN1r hA1f hB1f hA1r hB1r hAB1ne hAB1_cov
  have hu4 := (mem_u4Set_iff M).mp hU4
  have hA1_ge2 : 2 ≤ A₁.card := by have := N₁.rk_le_card A₁; omega
  have hB1_ge2 : 2 ≤ B₁.card := by have := N₁.rk_le_card B₁; omega
  have hn1_eq : Fintype.card (M.CoverAtom L₁) = 4 := by
    have h4 := hu4.2.2.1
    rw [← hW1_1, simple_rank1_flats _ hN1S, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ] at h4
    exact h4
  have hn1_sum : 4 = (A₁ \ B₁).card + (B₁ \ A₁).card + (A₁ ∩ B₁).card := by
    have hc := finset_card_union_decomp A₁ B₁
    rw [hAB1_cov, Finset.card_univ, hn1_eq] at hc
    exact hc
  have hAs1 := Finset.card_sdiff_add_card_inter A₁ B₁
  have hBs1 : (B₁ \ A₁).card + (A₁ ∩ B₁).card = B₁.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B₁ A₁
  have hAB1_0 : (A₁ ∩ B₁).card = 0 := by
    rw [hW2_1, hu4.2.2.2] at hb1_eq
    change (A₁ ∩ B₁).card ≤ 1 at hAB1_le1
    change 6 = 2 + (A₁ \ B₁).card * (B₁ \ A₁).card at hb1_eq
    by_contra hne0
    have : (A₁ ∩ B₁).card = 1 := by omega
    have hsum3 : (A₁ \ B₁).card + (B₁ \ A₁).card = 3 := by omega
    have hmul4 : (A₁ \ B₁).card * (B₁ \ A₁).card = 4 := by omega
    have hc : (A₁ \ B₁).card = 0 ∨ (A₁ \ B₁).card = 1 ∨ (A₁ \ B₁).card = 2 ∨ (A₁ \ B₁).card = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] at hsum3 hmul4 <;> omega
  have hAB1_emp : A₁ ∩ B₁ = ∅ := Finset.card_eq_zero.mp hAB1_0
  have hA1_2 : A₁.card = 2 := by omega
  have hB1_2 : B₁.card = 2 := by omega
  have hH23_eq : H₂ ∩ H₃ = L₁ := by
    have h := M.liftCover_inter hL1f A₁ B₁
    rw [hAB1_emp, M.liftCover_empty, M.liftCover_flatToCover hL1f h2f hL1_H2,
      M.liftCover_flatToCover hL1f h3f hL1_H3] at h
    exact h.symm
  -- Hence `H₃ \ L₁ = L₂`, `H₂ \ L₁ = L₃`, `L₂.card = 2`, `L₃.card = 2`, and `univ = L₁ ∪ L₂ ∪ L₃`!
  have hH3_sdiff : H₃ \ L₁ = L₂ := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hx3 := (Finset.mem_sdiff.mp hx).1; have hxnot1 := (Finset.mem_sdiff.mp hx).2
      have hxnot2 : x ∉ H₂ := fun hx2 => hxnot1 (hH23_eq ▸ Finset.mem_inter.mpr ⟨hx2, hx3⟩)
      exact M.subset_cl H₂ᶜ (Finset.mem_compl.mpr hxnot2)
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hL2_H3 hx, fun hx1 => Finset.notMem_empty x (hdisj12 ▸ Finset.mem_inter.mpr ⟨hx1, hx⟩)⟩
  have hH2_sdiff : H₂ \ L₁ = L₃ := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hx2 := (Finset.mem_sdiff.mp hx).1; have hxnot1 := (Finset.mem_sdiff.mp hx).2
      have hxnot3 : x ∉ H₃ := fun hx3 => hxnot1 (hH23_eq ▸ Finset.mem_inter.mpr ⟨hx2, hx3⟩)
      exact M.subset_cl H₃ᶜ (Finset.mem_compl.mpr hxnot3)
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hL3_H2 hx, fun hx1 => Finset.notMem_empty x (hdisj13 ▸ Finset.mem_inter.mpr ⟨hx1, hx⟩)⟩
  have hL2_card2 : L₂.card = 2 := by
    have hge2 : 2 ≤ L₂.card := by have := M.rk_le_card L₂; omega
    -- Distinct points of `L₂` map to distinct atoms in `B₁` (`B₁.card = 2`)!
    have hinj : Set.InjOn (fun u => M.cl (insert u L₁)) ((L₂ : Finset α) : Set α) := fun u hu v hv heq => by
      dsimp only at heq
      by_contra huv
      have hL2_eq : M.cl ({u, v} : Finset α) = L₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
        (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
        (by rw [M.rk_cl, simple_rk_pair M hS huv, hrL2])
      have hsub : L₁ ∪ L₂ ⊆ M.cl (insert u L₁) := Finset.union_subset ((Finset.subset_insert u L₁).trans (M.subset_cl _))
        (hL2_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
          (M.subset_cl _ (Finset.mem_insert_self u L₁))
          (Finset.singleton_subset_iff.mpr (heq.symm ▸ M.subset_cl _ (Finset.mem_insert_self v L₁)))))
      have hunot : u ∉ L₁ := fun hu1 => Finset.notMem_empty u (hdisj12 ▸ Finset.mem_inter.mpr ⟨hu1, hu⟩)
      have := M.rk_mono hsub; rw [rk_cl_insert_eq_succ M hL1f hunot, hrL1] at this
      dsimp only [L₁, L₂] at this; omega
    have himg : L₂.image (fun u => M.cl (insert u L₁)) ⊆ B₁.image Subtype.val := by
      intro P hP; rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
      have hunot : u ∉ L₁ := fun hu1 => Finset.notMem_empty u (hdisj12 ▸ Finset.mem_inter.mpr ⟨hu1, hu⟩)
      have hPsl : M.cl (insert u L₁) ∈ M.slice L₁ Finset.univ 1 := (M.mem_slice_iff).mpr
        ⟨M.isFlat_cl _, (Finset.subset_insert u L₁).trans (M.subset_cl _), Finset.subset_univ _,
         by rw [rk_cl_insert_eq_succ M hL1f hunot, hrL1]⟩
      refine Finset.mem_image.mpr ⟨⟨M.cl (insert u L₁), hPsl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.cl_subset_of_isFlat h3f (Finset.insert_subset (hL2_H3 hu) hL1_H3)⟩, rfl⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj] at hc
    have hle := le_trans hc Finset.card_image_le; omega
  have hL3_card2 : L₃.card = 2 := by
    have hge2 : 2 ≤ L₃.card := by have := M.rk_le_card L₃; omega
    have hinj : Set.InjOn (fun u => M.cl (insert u L₁)) ((L₃ : Finset α) : Set α) := fun u hu v hv heq => by
      dsimp only at heq
      by_contra huv
      have hL3_eq : M.cl ({u, v} : Finset α) = L₃ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
        (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
        (by rw [M.rk_cl, simple_rk_pair M hS huv, hrL3])
      have hsub : L₁ ∪ L₃ ⊆ M.cl (insert u L₁) := Finset.union_subset ((Finset.subset_insert u L₁).trans (M.subset_cl _))
        (hL3_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
          (M.subset_cl _ (Finset.mem_insert_self u L₁))
          (Finset.singleton_subset_iff.mpr (heq.symm ▸ M.subset_cl _ (Finset.mem_insert_self v L₁)))))
      have hunot : u ∉ L₁ := fun hu1 => Finset.notMem_empty u (hdisj13 ▸ Finset.mem_inter.mpr ⟨hu1, hu⟩)
      have := M.rk_mono hsub; rw [rk_cl_insert_eq_succ M hL1f hunot, hrL1] at this
      dsimp only [L₁, L₃] at this; omega
    have himg : L₃.image (fun u => M.cl (insert u L₁)) ⊆ A₁.image Subtype.val := by
      intro P hP; rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
      have hunot : u ∉ L₁ := fun hu1 => Finset.notMem_empty u (hdisj13 ▸ Finset.mem_inter.mpr ⟨hu1, hu⟩)
      have hPsl : M.cl (insert u L₁) ∈ M.slice L₁ Finset.univ 1 := (M.mem_slice_iff).mpr
        ⟨M.isFlat_cl _, (Finset.subset_insert u L₁).trans (M.subset_cl _), Finset.subset_univ _,
         by rw [rk_cl_insert_eq_succ M hL1f hunot, hrL1]⟩
      refine Finset.mem_image.mpr ⟨⟨M.cl (insert u L₁), hPsl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.cl_subset_of_isFlat h2f (Finset.insert_subset (hL3_H2 hu) hL1_H2)⟩, rfl⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj] at hc
    have hle := le_trans hc Finset.card_image_le; omega
  have huniv_L123 : L₁ ∪ L₂ ∪ L₃ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx1 : x ∈ L₁
    · exact Or.inl (Or.inl hx1)
    · rcases Finset.mem_union.mp (hcov23 ▸ Finset.mem_univ x) with hx2 | hx3
      · exact Or.inr (hH2_sdiff ▸ Finset.mem_sdiff.mpr ⟨hx2, hx1⟩)
      · exact Or.inl (Or.inr (hH3_sdiff ▸ Finset.mem_sdiff.mpr ⟨hx3, hx1⟩))
  -- Prove `(L₁ ∩ H₁).Nonempty` (else every `X ∈ hypsAbove M L₁ \ {H₂, H₃}` has `rk(X ∩ H₁) ≤ 2`, so `g2Deg H₁ ≤ 2`!).
  have hL1H1_ne : (L₁ ∩ H₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnbhd_sub : g2Nbhd M H₁ ⊆ {H₂, H₃} := by
      intro X hX
      have hX4 := (Finset.mem_filter.mp hX).1
      have hXf := (M.mem_flats_iff).mp (Finset.mem_filter.mp hX4).1
      have hXr := (Finset.mem_filter.mp hX4).2
      have hL1X := (g2_adj_compl_subset M (Finset.mem_filter.mp h1t2).1 hX).2
      by_contra hnot23
      have hXne2 : X ≠ H₂ := fun h => hnot23 (h ▸ Finset.mem_insert_self H₂ {H₃})
      have hXne3 : X ≠ H₃ := fun h => hnot23 (by rw [h]; simp)
      -- Inside `N₁`, `X / L₁` is a cross-line `{a, b}` (`a ∈ A₁, b ∈ B₁`), so `X \ L₁` has 1 pt in `L₃` and 1 pt in `L₂`!
      have hX_L2 : (X ∩ L₂).card ≤ 1 := by
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (X ∩ L₂).card)
        have hL2_eq : M.cl ({u, v} : Finset α) = L₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (Finset.mem_inter.mp hu).2
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).2)))
          (by rw [M.rk_cl, simple_rk_pair M hS huv, hrL2])
        have hL2X : L₂ ⊆ X := hL2_eq ▸ M.cl_subset_of_isFlat hXf
          (Finset.insert_subset (Finset.mem_inter.mp hu).1 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1))
        have hH3X : H₃ ⊆ X := hH3_eq ▸ M.cl_subset_of_isFlat hXf (Finset.union_subset hL1X hL2X)
        exact hXne3 (M.eq_of_subset_of_rk_eq h3f hH3X (by omega)).symm
      have hX_L3 : (X ∩ L₃).card ≤ 1 := by
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (X ∩ L₃).card)
        have hL3_eq : M.cl ({u, v} : Finset α) = L₃ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset (Finset.mem_inter.mp hu).2
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).2)))
          (by rw [M.rk_cl, simple_rk_pair M hS huv, hrL3])
        have hL3X : L₃ ⊆ X := hL3_eq ▸ M.cl_subset_of_isFlat hXf
          (Finset.insert_subset (Finset.mem_inter.mp hu).1 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1))
        have hH2X : H₂ ⊆ X := hH2_eq ▸ M.cl_subset_of_isFlat hXf (Finset.union_subset hL1X hL3X)
        exact hXne2 (M.eq_of_subset_of_rk_eq h2f hH2X (by omega)).symm
      have hXH1_sub : H₁ ∩ X ⊆ (X ∩ L₂) ∪ (X ∩ L₃) := fun x hx => by
        have hxH1 := (Finset.mem_inter.mp hx).1; have hxX := (Finset.mem_inter.mp hx).2
        rcases Finset.mem_union.mp (huniv_L123 ▸ Finset.mem_univ x) with h12' | hx3
        · rcases Finset.mem_union.mp h12' with hx1 | hx2
          · exact (Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨hx1, hxH1⟩)).elim
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxX, hx2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxX, hx3⟩)
      have hcard_le2 : (H₁ ∩ X).card ≤ 2 := le_trans (Finset.card_le_card hXH1_sub)
        (le_trans (Finset.card_union_le _ _) (by omega))
      have hrk_le2 : M.rk (H₁ ∩ X) ≤ 2 := le_trans (M.rk_le_card _) hcard_le2
      have hP3 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hX).2.2).1).2
      omega
    have hc := Finset.card_le_card hnbhd_sub
    have hle2 : ({H₂, H₃} : Finset (Finset α)).card ≤ 2 := le_trans (Finset.card_insert_le H₂ {H₃}) (by simp)
    have h1deg' : 4 ≤ (g2Nbhd M H₁).card := h1deg
    omega
  -- So `L₁ ∩ H₁ = {r₁}` (since `L₁ ⊈ H₁`), giving `3 ≤ L₁.card` and `H₁ = insert r₁ (L₂ ∪ L₃)`!
  have hL1_not_H1 : ¬ (L₁ ⊆ H₁) := fun hsub => by
    have hH1c_sub : H₁ᶜ ⊆ H₁ := (M.subset_cl H₁ᶜ).trans hsub
    have hH1u : H₁ = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]; by_contra h; exact h (hH1c_sub (Finset.mem_compl.mpr h))
    rw [hH1u] at h1r; change M.rank = 4 at h1r; omega
  have hL1H1_rk1 : M.rk (L₁ ∩ H₁) = 1 := by
    obtain ⟨r, hr⟩ := hL1H1_ne
    have hge1 : 1 ≤ M.rk (L₁ ∩ H₁) := by
      have := M.rk_mono (Finset.singleton_subset_iff.mpr hr); rwa [simple_rk_singleton M hS r] at this
    have hne : L₁ ∩ H₁ ≠ L₁ := fun h => hL1_not_H1 (h ▸ Finset.inter_subset_right)
    have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hL1f h1f)
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
    omega
  obtain ⟨r₁, hr1_eq⟩ := (simple_rk_eq_one_iff M hS (M.isFlat_inter hL1f h1f)).mp hL1H1_rk1
  have hr1_L1 : r₁ ∈ L₁ := (Finset.mem_inter.mp (hr1_eq ▸ Finset.mem_singleton_self r₁)).1
  have hr1_H1 : r₁ ∈ H₁ := (Finset.mem_inter.mp (hr1_eq ▸ Finset.mem_singleton_self r₁)).2
  have hL1_ge3 : 3 ≤ L₁.card := by
    have hHc2 : 2 ≤ H₁ᶜ.card := by have := M.rk_le_card H₁ᶜ; have := (Finset.mem_filter.mp h1t2).2; omega
    have hsub : insert r₁ H₁ᶜ ⊆ L₁ := Finset.insert_subset hr1_L1 (M.subset_cl H₁ᶜ)
    have hr1_notc : r₁ ∉ H₁ᶜ := fun h => (Finset.mem_compl.mp h) hr1_H1
    have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hr1_notc] at this; omega
  have hH1_sdiff_L2 : H₁ \ L₂ = insert r₁ L₃ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hxH1, hxnot2⟩
      rcases Finset.mem_union.mp (huniv_L123 ▸ Finset.mem_univ x) with h12' | hx3
      · rcases Finset.mem_union.mp h12' with hx1 | hx2
        · exact Or.inl (Finset.mem_singleton.mp (hr1_eq ▸ Finset.mem_inter.mpr ⟨hx1, hxH1⟩))
        · exact (hxnot2 hx2).elim
      · exact Or.inr hx3
    · rintro (rfl | hx3)
      · exact ⟨hr1_H1, fun h => Finset.notMem_empty x (hdisj12 ▸ Finset.mem_inter.mpr ⟨hr1_L1, h⟩)⟩
      · exact ⟨hL3_H1 hx3, fun h => Finset.notMem_empty x (hdisj23 ▸ Finset.mem_inter.mpr ⟨h, hx3⟩)⟩
  -- Now inspect `N₂ := si(M / L₂)` covered by `A₂ := H₃ / L₂` (size `= L₁.card`) and `B₂ := H₁ / L₂` (size `= 3`),
  -- meeting at the unique plane `o₂ := cl (insert r₁ L₂)`!
  let hL2f : M.IsFlat L₂ := M.isFlat_cl H₂ᶜ
  let N₂ := M.contractFlat hL2f
  obtain ⟨hN2S, hN2r, hW1_2, hW2_2, _, _⟩ := contractFlat_line_stats M hS hr hL2f hrL2
  let A₂ := M.flatToCover L₂ H₃
  let B₂ := M.flatToCover L₂ H₁
  have hcov31 : H₃ ∪ H₁ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases Finset.mem_union.mp (huniv_L123 ▸ Finset.mem_univ x) with h12' | hx3
    · rcases Finset.mem_union.mp h12' with hx1 | hx2
      · exact Or.inl (hL1_H3 hx1)
      · exact Or.inl (hL2_H3 hx2)
    · exact Or.inr (hL3_H1 hx3)
  have hAB2_cov : A₂ ∪ B₂ = Finset.univ := by
    ext P; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hPsl := (M.mem_slice_iff).mp P.2
    have hnot : ¬ (P.1 ⊆ L₂) := fun hs => by have := M.rk_mono hs; omega
    obtain ⟨x, hxP, hxnot⟩ := Finset.not_subset.mp hnot
    have hPeq : M.cl (insert x L₂) = P.1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hPsl.1 (Finset.insert_subset hxP hPsl.2.1))
      (by rw [rk_cl_insert_eq_succ M hL2f hxnot, hrL2]; omega)
    rcases Finset.mem_union.mp (hcov31 ▸ Finset.mem_univ x) with hx3 | hx1
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq ▸ M.cl_subset_of_isFlat h3f (Finset.insert_subset hx3 hL2_H3)⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq ▸ M.cl_subset_of_isFlat h1f (Finset.insert_subset hx1 hL2_H1)⟩
  have hA2f := M.isFlat_flatToCover_of_isFlat hL2f h3f hL2_H3
  have hB2f := M.isFlat_flatToCover_of_isFlat hL2f h1f hL2_H1
  have hA2r : N₂.rk A₂ = 2 := by
    have hA2_lift : M.liftCover L₂ A₂ = H₃ := M.liftCover_flatToCover hL2f h3f hL2_H3
    simp [N₂, contractFlat_rk, hA2_lift, h3r, hrL2]
  have hB2r : N₂.rk B₂ = 2 := by
    have hB2_lift : M.liftCover L₂ B₂ = H₁ := M.liftCover_flatToCover hL2f h1f hL2_H1
    simp [N₂, contractFlat_rk, hB2_lift, h1r, hrL2]
  have hAB2ne : A₂ ≠ B₂ := fun h => h13.symm (by
    have := congrArg (M.liftCover L₂) h
    rwa [M.liftCover_flatToCover hL2f h3f hL2_H3, M.liftCover_flatToCover hL2f h1f hL2_H1] at this)
  obtain ⟨hAB2_le1, _, hb2_eq, _, _⟩ := rank3_two_covering_lines N₂ hN2S hN2r hA2f hB2f hA2r hB2r hAB2ne hAB2_cov
  -- Compute exact `A₂.card = L₁.card`, `B₂.card = 3`, and `(A₂ ∩ B₂).card = 1`!
  have hA2_card : A₂.card = L₁.card := by
    have hH3_sdiff2 : H₃ \ L₂ = L₁ := by
      ext x; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hx3, hxnot2⟩
        by_contra hxnot1
        exact hxnot2 (hH3_sdiff ▸ Finset.mem_sdiff.mpr ⟨hx3, hxnot1⟩)
      · intro hx1
        exact ⟨hL1_H3 hx1, fun hx2 => Finset.notMem_empty x (hdisj12 ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩)⟩
    have hbi : A₂.image Subtype.val = L₁.image (fun u => M.cl (insert u L₂)) := by
      ext P; simp only [Finset.mem_image, A₂, flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨Q, hQ3, rfl⟩
        have hQsl := (M.mem_slice_iff).mp Q.2
        have hnot : ¬ (Q.1 ⊆ L₂) := fun hs => by have := M.rk_mono hs; omega
        obtain ⟨u, huQ, hunot⟩ := Finset.not_subset.mp hnot
        have hu1 : u ∈ L₁ := hH3_sdiff2 ▸ Finset.mem_sdiff.mpr ⟨hQ3 huQ, hunot⟩
        refine ⟨u, hu1, M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat hQsl.1 (Finset.insert_subset huQ hQsl.2.1))
          (by rw [rk_cl_insert_eq_succ M hL2f hunot, hrL2]; omega)⟩
      · rintro ⟨u, hu1, rfl⟩
        have hunot : u ∉ L₂ := fun h => Finset.notMem_empty u (hdisj12 ▸ Finset.mem_inter.mpr ⟨hu1, h⟩)
        have hPsl : M.cl (insert u L₂) ∈ M.slice L₂ Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨M.isFlat_cl _, (Finset.subset_insert u L₂).trans (M.subset_cl _), Finset.subset_univ _,
           by rw [rk_cl_insert_eq_succ M hL2f hunot, hrL2]⟩
        exact ⟨⟨M.cl (insert u L₂), hPsl⟩, M.cl_subset_of_isFlat h3f (Finset.insert_subset (hL1_H3 hu1) hL2_H3), rfl⟩
    have hinj : Set.InjOn (fun u => M.cl (insert u L₂)) ((L₁ : Finset α) : Set α) := fun u hu v hv heq => by
      dsimp only at heq
      by_contra huv
      have hL1_eq : M.cl ({u, v} : Finset α) = L₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
        (M.cl_subset_of_isFlat hL1f (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
        (by rw [M.rk_cl, simple_rk_pair M hS huv, hrL1])
      have hsub : L₁ ∪ L₂ ⊆ M.cl (insert u L₂) := Finset.union_subset
        (hL1_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
          (M.subset_cl _ (Finset.mem_insert_self u L₂))
          (Finset.singleton_subset_iff.mpr (heq.symm ▸ M.subset_cl _ (Finset.mem_insert_self v L₂)))))
        ((Finset.subset_insert u L₂).trans (M.subset_cl _))
      have hunot : u ∉ L₂ := fun h => Finset.notMem_empty u (hdisj12 ▸ Finset.mem_inter.mpr ⟨hu, h⟩)
      have := M.rk_mono hsub; rw [rk_cl_insert_eq_succ M hL2f hunot, hrL2] at this
      dsimp only [L₁, L₂] at this; omega
    have hc := congrArg Finset.card hbi
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_image_of_injOn hinj] at hc
    exact hc
  have hB2_card : B₂.card = 3 := by
    have hbi : B₂.image Subtype.val = (insert r₁ L₃).image (fun u => M.cl (insert u L₂)) := by
      ext P; simp only [Finset.mem_image, B₂, flatToCover, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨Q, hQ1, rfl⟩
        have hQsl := (M.mem_slice_iff).mp Q.2
        have hnot : ¬ (Q.1 ⊆ L₂) := fun hs => by have := M.rk_mono hs; omega
        obtain ⟨u, huQ, hunot⟩ := Finset.not_subset.mp hnot
        have hu : u ∈ insert r₁ L₃ := hH1_sdiff_L2 ▸ Finset.mem_sdiff.mpr ⟨hQ1 huQ, hunot⟩
        refine ⟨u, hu, M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat hQsl.1 (Finset.insert_subset huQ hQsl.2.1))
          (by rw [rk_cl_insert_eq_succ M hL2f hunot, hrL2]; omega)⟩
      · rintro ⟨u, hu, rfl⟩
        have huH1 : u ∈ H₁ := (Finset.mem_sdiff.mp (hH1_sdiff_L2.symm ▸ hu)).1
        have hunot : u ∉ L₂ := (Finset.mem_sdiff.mp (hH1_sdiff_L2.symm ▸ hu)).2
        have hPsl : M.cl (insert u L₂) ∈ M.slice L₂ Finset.univ 1 := (M.mem_slice_iff).mpr
          ⟨M.isFlat_cl _, (Finset.subset_insert u L₂).trans (M.subset_cl _), Finset.subset_univ _,
           by rw [rk_cl_insert_eq_succ M hL2f hunot, hrL2]⟩
        exact ⟨⟨M.cl (insert u L₂), hPsl⟩, M.cl_subset_of_isFlat h1f (Finset.insert_subset huH1 hL2_H1), rfl⟩
    have hinj : Set.InjOn (fun u => M.cl (insert u L₂)) ((insert r₁ L₃ : Finset α) : Set α) := by
      intro u hu v hv heq
      dsimp only at heq
      by_contra huv
      have hnot_r1_z : ∀ z ∈ L₃, M.cl (insert r₁ L₂) ≠ M.cl (insert z L₂) := fun z hz heqz => by
        have hsub : M.cl (insert r₁ L₂) ⊆ H₃ := M.cl_subset_of_isFlat h3f (Finset.insert_subset (hL1_H3 hr1_L1) hL2_H3)
        have hzH3 : z ∈ H₃ := hsub (heqz.symm ▸ M.subset_cl _ (Finset.mem_insert_self z L₂))
        have hznot1 : z ∉ L₁ := fun h => Finset.notMem_empty z (hdisj13 ▸ Finset.mem_inter.mpr ⟨h, hz⟩)
        have hzL2 : z ∈ L₂ := hH3_sdiff ▸ Finset.mem_sdiff.mpr ⟨hzH3, hznot1⟩
        exact Finset.notMem_empty z (hdisj23 ▸ Finset.mem_inter.mpr ⟨hzL2, hz⟩)
      rcases Finset.mem_insert.mp hu with rfl | hu3 <;> rcases Finset.mem_insert.mp hv with rfl | hv3
      · exact huv rfl
      · exact hnot_r1_z v hv3 heq
      · exact hnot_r1_z u hu3 heq.symm
      · have hL3_eq : M.cl ({u, v} : Finset α) = L₃ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset hu3 (Finset.singleton_subset_iff.mpr hv3)))
          (by rw [M.rk_cl, simple_rk_pair M hS huv, hrL3])
        have hsub : L₂ ∪ L₃ ⊆ M.cl (insert u L₂) := Finset.union_subset
          ((Finset.subset_insert u L₂).trans (M.subset_cl _))
          (hL3_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.insert_subset
            (M.subset_cl _ (Finset.mem_insert_self u L₂))
            (Finset.singleton_subset_iff.mpr (heq.symm ▸ M.subset_cl _ (Finset.mem_insert_self v L₂)))))
        have hunot : u ∉ L₂ := fun h => Finset.notMem_empty u (hdisj23 ▸ Finset.mem_inter.mpr ⟨h, hu3⟩)
        have := M.rk_mono hsub; rw [rk_cl_insert_eq_succ M hL2f hunot, hrL2] at this
        dsimp only [L₂, L₃] at this; omega
    have hr1_not3 : r₁ ∉ L₃ := fun h => Finset.notMem_empty r₁ (hdisj13 ▸ Finset.mem_inter.mpr ⟨hr1_L1, h⟩)
    have hc := congrArg Finset.card hbi
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_image_of_injOn hinj,
      Finset.card_insert_of_notMem hr1_not3, hL3_card2] at hc
    exact hc
  have hAB2_1 : (A₂ ∩ B₂).card = 1 := by
    have hr1_not2 : r₁ ∉ L₂ := fun h => Finset.notMem_empty r₁ (hdisj12 ▸ Finset.mem_inter.mpr ⟨hr1_L1, h⟩)
    have hPsl : M.cl (insert r₁ L₂) ∈ M.slice L₂ Finset.univ 1 := (M.mem_slice_iff).mpr
      ⟨M.isFlat_cl _, (Finset.subset_insert r₁ L₂).trans (M.subset_cl _), Finset.subset_univ _,
       by rw [rk_cl_insert_eq_succ M hL2f hr1_not2, hrL2]⟩
    let o₂ : M.CoverAtom L₂ := ⟨M.cl (insert r₁ L₂), hPsl⟩
    have ho2_in : o₂ ∈ A₂ ∩ B₂ := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.cl_subset_of_isFlat h3f (Finset.insert_subset (hL1_H3 hr1_L1) hL2_H3)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.cl_subset_of_isFlat h1f (Finset.insert_subset hr1_H1 hL2_H1)⟩⟩
    have hpos : 1 ≤ (A₂ ∩ B₂).card := Finset.card_pos.mpr ⟨o₂, ho2_in⟩
    change (A₂ ∩ B₂).card ≤ 1 at hAB2_le1
    omega
  -- Conclude `n₂ = L₁.card + 2` and `b₂ = 2 * L₁.card`!
  have hAs2 := Finset.card_sdiff_add_card_inter A₂ B₂
  have hBs2 : (B₂ \ A₂).card + (A₂ ∩ B₂).card = B₂.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B₂ A₂
  have hn2_eq : (planesAbove M L₂).card = L₁.card + 2 := by
    have hn2_card : Fintype.card (M.CoverAtom L₂) = (planesAbove M L₂).card := by
      rw [← hW1_2, simple_rank1_flats _ hN2S, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    have hc := finset_card_union_decomp A₂ B₂
    rw [hAB2_cov, Finset.card_univ, hn2_card] at hc
    omega
  have hb2_eq' : (hypsAbove M L₂).card = 2 * L₁.card := by
    rw [hW2_2] at hb2_eq
    change (hypsAbove M L₂).card = 2 + (A₂ \ B₂).card * (B₂ \ A₂).card at hb2_eq
    have h1 : (A₂ \ B₂).card = L₁.card - 1 := by omega
    have h2 : (B₂ \ A₂).card = 2 := by omega
    rw [h1, h2] at hb2_eq; omega
  by_cases hL1_3 : L₁.card = 3
  · left; omega
  · right; omega

/-! ### 4. Section 5.4: Final Margin Accounting (`1 ≤ Δ₅(M)`) -/

/-- **Section 5.4 Main Theorem:** Every connected, non-two-plane simple rank-5 matroid `M`
satisfies `1 ≤ Δ₅(M) = z₁(M)² + 2 z₁(M) + 5 - 4 z₂(M)`. -/
theorem simple_rank5_connected_nonTwoPlane_disc_pos (M : FinMatroid α) (hS : M.IsSimple)
    (hr : M.rank = 5) (hconn : M.IsConnected) (hntp : ¬ M.IsTwoPlaneUnion) :
    1 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  have hmargin := four_margin_le_disc M hS hr hconn hntp
  obtain ⟨_, _, _, hT2_le3, _⟩ := lemma51_structure M hS hr hconn hntp
  let H4 := M.flats.filter (fun H => M.rk H = 4)
  let Hle2 := H4.filter (fun K => g2Deg M K ≤ 2)
  let net (H : Finset α) : ℤ := fourDelta M H + ∑ X ∈ credSet M H, (3 - (g2Deg M X : ℤ))
  -- 1. Drop `T₃^{≥4}` (each term `≥ 7 ≥ 0`) and keep disjoint `credSet M H ⊆ Hle2`!
  have hT3_nonneg : 0 ≤ ∑ H ∈ t3Ge4Set M, ((g2Deg M H : ℤ) ^ 2 - 2 * (g2Deg M H : ℤ) - 1) := by
    refine Finset.sum_nonneg fun H hH => ?_
    have hd4 : (4 : ℤ) ≤ (g2Deg M H : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hH).2.2
    nlinarith only [hd4]
  have hcred_le : ∑ H ∈ t2Ge4Set M, ∑ X ∈ credSet M H, (3 - (g2Deg M X : ℤ)) ≤
      ∑ K ∈ Hle2, (3 - (g2Deg M K : ℤ)) := by
    have hpw : Set.PairwiseDisjoint ((t2Ge4Set M : Finset (Finset α)) : Set (Finset α)) (credSet M) :=
      fun H₁ h1 H₂ h2 hne => credSet_disjoint M (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
    rw [← Finset.sum_biUnion hpw]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · refine Finset.biUnion_subset.mpr fun H _ X hX => ?_
      have hx := Finset.mem_filter.mp hX
      have hxh := (mem_hypsAbove_iff M).mp hx.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hxh.1, hxh.2.1⟩, by omega⟩
    · intro K hK _
      have hd2 : g2Deg M K ≤ 2 := (Finset.mem_filter.mp hK).2
      omega
  have h5_net : 5 + ∑ H ∈ t2Ge4Set M, net H ≤
      M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
    have hnet_sum : ∑ H ∈ t2Ge4Set M, net H =
        (∑ H ∈ t2Ge4Set M, fourDelta M H) +
        (∑ H ∈ t2Ge4Set M, ∑ X ∈ credSet M H, (3 - (g2Deg M X : ℤ))) :=
      Finset.sum_add_distrib
    dsimp only [Hle2, H4] at hcred_le
    linarith only [hmargin, hT3_nonneg, hcred_le, hnet_sum]
  -- Helper: `credSet` sum is always `≥ 0`, and `≥ 4` whenever `2 ≤ (credSet M H).card`.
  have hcred_nn : ∀ H : Finset α, 0 ≤ ∑ X ∈ credSet M H, (3 - (g2Deg M X : ℤ)) := fun H =>
    Finset.sum_nonneg fun X hX => by have := (Finset.mem_filter.mp hX).2.1; omega
  have hcred_ge4 : ∀ H : Finset α, 2 ≤ (credSet M H).card →
      4 ≤ ∑ X ∈ credSet M H, (3 - (g2Deg M X : ℤ)) := fun H hc2 => by
    have h1 : ∑ _X ∈ credSet M H, (2 : ℤ) ≤ ∑ X ∈ credSet M H, (3 - (g2Deg M X : ℤ)) :=
      Finset.sum_le_sum fun X hX => by have := (Finset.mem_filter.mp hX).2.1; omega
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hc2z : (2 : ℤ) ≤ ((credSet M H).card : ℤ) := by exact_mod_cast hc2
    linarith
  -- Helper: when `H ∈ t2Ge4Set M` and `∃ H' ∈ t2Set M, H' ≠ H`, classify `net H`!
  have hnet_ge2_T2 : ∀ {H H' : Finset α}, H ∈ t2Ge4Set M → H' ∈ t2Set M → H' ≠ H →
      (M.cl Hᶜ ∉ u4Set M → -1 ≤ net H) ∧
      (M.cl Hᶜ ∈ u4Set M → -3 ≤ net H) ∧
      (M.cl Hᶜ ∈ u4Set M → M.cl Hᶜ ∩ H = ∅ → -2 ≤ net H) := by
    intro H H' hH hH' hne
    obtain ⟨_, hb4, _, h8, h6, h5, h4⟩ := lemma52_part1 M hS hr hconn hntp hH
    obtain ⟨h7_22, hu4_empty, _, h5pt_cred⟩ := lemma52_part2 M hS hr hconn hntp hH hH' hne
    have hnn := hcred_nn H
    refine ⟨?_, ?_, ?_⟩
    · intro hnotU4
      by_cases hb8 : 8 ≤ (hypsAbove M (M.cl Hᶜ)).card
      · have := h8 hb8; dsimp only [net]; linarith
      · by_cases hb7 : (hypsAbove M (M.cl Hᶜ)).card = 7
        · have := h7_22 hb7; dsimp only [net]; linarith
        · have hb456 : (hypsAbove M (M.cl Hᶜ)).card = 4 ∨ (hypsAbove M (M.cl Hᶜ)).card = 5 ∨
              (hypsAbove M (M.cl Hᶜ)).card = 6 := by omega
          rcases hb456 with hb4' | hb5' | hb6'
          · have := h4 hb4'; dsimp only [net]; linarith
          · have := h5 hb5'; dsimp only [net]; linarith
          · rcases h6 hb6' with ⟨_, h13⟩ | ⟨hU4, _, _⟩ | ⟨hn5, _, hm3⟩
            · dsimp only [net]; linarith
            · exact (hnotU4 hU4).elim
            · have hge4 := hcred_ge4 H (h5pt_cred hn5 hb6')
              dsimp only [net]; linarith
    · intro hU4
      have hb6 : (hypsAbove M (M.cl Hᶜ)).card = 6 := ((mem_u4Set_iff M).mp hU4).2.2.2
      have hn4 : (planesAbove M (M.cl Hᶜ)).card = 4 := ((mem_u4Set_iff M).mp hU4).2.2.1
      rcases h6 hb6 with ⟨hn6, _⟩ | ⟨_, _, hm3⟩ | ⟨hn5, _⟩
      · omega
      · dsimp only [net]; linarith
      · omega
    · intro hU4 hemp
      have := hu4_empty hU4 hemp; dsimp only [net]; linarith
  -- Split on `(t2Ge4Set M).card ∈ {0, 1, 2, 3}`!
  have hcard_le3 : (t2Ge4Set M).card ≤ 3 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hT2_le3
  have hcases : (t2Ge4Set M).card = 0 ∨ (t2Ge4Set M).card = 1 ∨
      (t2Ge4Set M).card = 2 ∨ (t2Ge4Set M).card = 3 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3
  · -- `|T₂^{≥4}| = 0`: `5 ≤ Δ₅`!
    rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at h5_net; linarith
  · -- `|T₂^{≥4}| = 1`: `5 - 4 = 1 ≤ Δ₅`!
    obtain ⟨H, hHeq⟩ := Finset.card_eq_one.mp hc1
    have hH : H ∈ t2Ge4Set M := hHeq ▸ Finset.mem_singleton_self H
    have hm4 := (lemma52_part1 M hS hr hconn hntp hH).2.2.1
    have hnn := hcred_nn H
    rw [hHeq, Finset.sum_singleton] at h5_net
    dsimp only [net] at h5_net; linarith
  · -- `|T₂^{≥4}| = 2`: sum of the two nets `≥ -4`, so `5 - 4 = 1 ≤ Δ₅`!
    obtain ⟨H₁, H₂, h12, hEq⟩ := Finset.card_eq_two.mp hc2
    have h1 : H₁ ∈ t2Ge4Set M := hEq ▸ Finset.mem_insert_self H₁ {H₂}
    have h2 : H₂ ∈ t2Ge4Set M := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂)
    have h1t2 := (Finset.mem_filter.mp h1).1
    have h2t2 := (Finset.mem_filter.mp h2).1
    obtain ⟨h1_notU, h1_U, h1_Uemp⟩ := hnet_ge2_T2 h1 h2t2 h12.symm
    obtain ⟨h2_notU, h2_U, h2_Uemp⟩ := hnet_ge2_T2 h2 h1t2 h12
    have hsum_ge : -4 ≤ net H₁ + net H₂ := by
      by_cases hU1 : M.cl H₁ᶜ ∈ u4Set M
      · by_cases h1e : M.cl H₁ᶜ ∩ H₁ = ∅
        · by_cases hU2 : M.cl H₂ᶜ ∈ u4Set M
          · by_cases h2e : M.cl H₂ᶜ ∩ H₂ = ∅
            · linarith [h1_Uemp hU1 h1e, h2_Uemp hU2 h2e]
            · have hnot1 := (lemma52_part2 M hS hr hconn hntp h2 h1t2 h12).2.2.1 hU2 (Finset.nonempty_iff_ne_empty.mpr h2e)
              exact (hnot1 hU1).elim
          · linarith [h1_Uemp hU1 h1e, h2_notU hU2]
        · have hnot2 := (lemma52_part2 M hS hr hconn hntp h1 h2t2 h12.symm).2.2.1 hU1 (Finset.nonempty_iff_ne_empty.mpr h1e)
          linarith [h1_U hU1, h2_notU hnot2]
      · by_cases hU2 : M.cl H₂ᶜ ∈ u4Set M
        · linarith [h1_notU hU1, h2_U hU2]
        · linarith [h1_notU hU1, h2_notU hU2]
    rw [hEq, Finset.sum_pair h12] at h5_net
    linarith
  · -- `|T₂^{≥4}| = 3`: extract `H₁, H₂, H₃` pairwise distinct!
    obtain ⟨H₁, h1, hrest2⟩ : ∃ H₁ ∈ t2Ge4Set M, ((t2Ge4Set M).erase H₁).card = 2 := by
      obtain ⟨H₁, h1⟩ := Finset.card_pos.mp (by omega : 0 < (t2Ge4Set M).card)
      exact ⟨H₁, h1, by rw [Finset.card_erase_of_mem h1, hc3]⟩
    obtain ⟨H₂, H₃, h23, hEq_er⟩ := Finset.card_eq_two.mp hrest2
    have h2m := Finset.mem_erase.mp (hEq_er ▸ Finset.mem_insert_self H₂ {H₃})
    have h3m := Finset.mem_erase.mp (hEq_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H₃))
    have h12 : H₁ ≠ H₂ := h2m.1.symm
    have h13 : H₁ ≠ H₃ := h3m.1.symm
    have h2 : H₂ ∈ t2Ge4Set M := h2m.2
    have h3 : H₃ ∈ t2Ge4Set M := h3m.2
    have h1t2 := (Finset.mem_filter.mp h1).1
    have h2t2 := (Finset.mem_filter.mp h2).1
    have h3t2 := (Finset.mem_filter.mp h3).1
    have hEq3 : t2Ge4Set M = {H₁, H₂, H₃} := by
      rw [← Finset.insert_erase h1, hEq_er]
    have hnot1 : H₁ ∉ ({H₂, H₃} : Finset (Finset α)) := by simp [h12, h13]
    rw [hEq3, Finset.sum_insert hnot1, Finset.sum_pair h23] at h5_net
    -- Helper: if `H_a` has `L_{H_a} ∈ u4Set M`, then BOTH other vertices have `1 ≤ net`!
    have hother_pos : ∀ {Ha Hb Hc : Finset α},
        Ha ∈ t2Ge4Set M → Hb ∈ t2Ge4Set M → Hc ∈ t2Ge4Set M →
        Ha ≠ Hb → Ha ≠ Hc → Hb ≠ Hc → M.cl Haᶜ ∈ u4Set M →
        1 ≤ net Hb := by
      intro Ha Hb Hc ha hb hc hab hac hbc hUa
      have hbt2 := (Finset.mem_filter.mp hb).1
      have hct2 := (Finset.mem_filter.mp hc).1
      have hdisj := lemma52_part3 M hS hr hconn hntp ha hbt2 hct2 hab hac hbc hUa
      obtain ⟨_, _, _, h8, h6, _, _⟩ := lemma52_part1 M hS hr hconn hntp hb
      obtain ⟨_, _, _, h5pt⟩ := lemma52_part2 M hS hr hconn hntp hb hct2 hbc.symm
      rcases hdisj with ⟨hn5, hb6⟩ | hb8
      · rcases h6 hb6 with ⟨hn6, _⟩ | ⟨hUb, _, _⟩ | ⟨_, _, hm3⟩
        · omega
        · have := ((mem_u4Set_iff M).mp hUb).2.2.1; omega
        · have hge4 := hcred_ge4 Hb (h5pt hn5 hb6)
          dsimp only [net]; linarith
      · have := h8 hb8; have := hcred_nn Hb; dsimp only [net]; linarith
    obtain ⟨h1_notU, h1_U, _⟩ := hnet_ge2_T2 h1 h2t2 h12.symm
    obtain ⟨h2_notU, h2_U, _⟩ := hnet_ge2_T2 h2 h1t2 h12
    obtain ⟨h3_notU, h3_U, _⟩ := hnet_ge2_T2 h3 h1t2 h13
    by_cases hU1 : M.cl H₁ᶜ ∈ u4Set M
    · have hp2 := hother_pos h1 h2 h3 h12 h13 h23 hU1
      have hp3 := hother_pos h1 h3 h2 h13 h12 h23.symm hU1
      linarith [h1_U hU1]
    · by_cases hU2 : M.cl H₂ᶜ ∈ u4Set M
      · have hp1 := hother_pos h2 h1 h3 h12.symm h23 h13 hU2
        have hp3 := hother_pos h2 h3 h1 h23 h12.symm h13.symm hU2
        linarith [h2_U hU2]
      · by_cases hU3 : M.cl H₃ᶜ ∈ u4Set M
        · have hp1 := hother_pos h3 h1 h2 h13.symm h23.symm h12 hU3
          have hp2 := hother_pos h3 h2 h1 h23.symm h13.symm h12.symm hU3
          linarith [h3_U hU3]
        · linarith [h1_notU hU1, h2_notU hU2, h3_notU hU3]

end Sec54Margin

end ZmRank5RealRoots
