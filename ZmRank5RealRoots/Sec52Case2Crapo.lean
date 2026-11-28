module

public import ZmRank5RealRoots.Sec52TwoPlane

/-!
# Section 5.2 Case 2: Disjoint Two-Plane Unions via Crapo Modular Cut Extension

Proves:
1. **Crapo's Single-Element Extension Theorem (Crapo 1965):** Given any finite matroid
   `M : FinMatroid α` and any modular cut `MC : Finset (Finset α)`, constructs the single-element
   extension `crapoExt M MC : FinMatroid (Option α)` verifying all three Whitney rank axioms,
   simplicity, rank preservation, and `FlatIso (del (crapoExt M MC) none) M`.
2. **Modular Cut `M̃` for Disjoint Two-Plane Unions:** For any simple rank-5 matroid `M` with
   two disjoint rank-3 flats `S_A, S_B` (`S_A ∪ S_B = univ`, `S_A ∩ S_B = ∅`), establishes
   properties (a)–(e) and proves that `M̃` is a modular cut containing `S_A, S_B, univ` and no
   flats of rank `≤ 1`.
3. **Reduction to Case 1 (`simple_rank5_disjoint_twoPlane_disc_nonneg` &
   `simple_rank5_twoPlane_disc_nonneg`):** In `M' := crapoExt M M̃`, `S_A' = insert none S_A`
   and `S_B' = insert none S_B` form a parallel connection with `rk (S_A' \ {none}) = rk (S_B' \ {none}) = 3`,
   so no hyperplane collapses on deleting `none`, giving `z₁(M) = z₁(M')`, `z₂(M) ≤ z₂(M')`
   (by `simple_rank5_gamma2_del_ge`), and `Δ₅(M) ≥ Δ₅(M') ≥ 0` by Section 5.2 Case 1.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section CrapoAndCase2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Explicit Crapo Single-Element Extension on `Option α` -/

/-- Underlying `α`-elements of a subset of `Option α`. -/
def stripOpt (S : Finset (Option α)) : Finset α :=
  Finset.univ.filter (fun x : α => some x ∈ S)

lemma mem_stripOpt {S : Finset (Option α)} {x : α} :
    x ∈ stripOpt S ↔ some x ∈ S := by
  simp [stripOpt]

lemma stripOpt_mono {S T : Finset (Option α)} (h : S ⊆ T) : stripOpt S ⊆ stripOpt T := by
  intro x hx; rw [mem_stripOpt] at hx ⊢; exact h hx

lemma stripOpt_union (S T : Finset (Option α)) :
    stripOpt (S ∪ T) = stripOpt S ∪ stripOpt T := by
  ext x; simp [stripOpt]

lemma stripOpt_inter (S T : Finset (Option α)) :
    stripOpt (S ∩ T) = stripOpt S ∩ stripOpt T := by
  ext x; simp [stripOpt]

lemma stripOpt_univ : stripOpt (Finset.univ : Finset (Option α)) = Finset.univ := by
  ext x; simp [stripOpt]

lemma stripOpt_card (S : Finset (Option α)) :
    S.card = (stripOpt S).card + (if none ∈ S then 1 else 0) := by
  have hpart : S = (stripOpt S).image some ∪ (if none ∈ S then {none} else ∅) := by
    ext z
    cases z with
    | none =>
      by_cases hn : none ∈ S <;> simp [hn]
    | some x =>
      by_cases hn : none ∈ S <;> simp [hn, stripOpt]
  have hdisj : Disjoint ((stripOpt S).image some) (if none ∈ S then {none} else ∅) := by
    by_cases hn : none ∈ S
    · simp only [hn, ↓reduceIte]
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
      exact Option.some_ne_none x (Finset.mem_singleton.mp h2)
    · simp [hn]
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Option.some_injective α)]
  by_cases hn : none ∈ S <;> simp [hn]

/-- Crapo's single-element extension `M ∪ {none}` determined by a modular cut `MC` of `M`. -/
noncomputable def crapoExt (M : FinMatroid α) (MC : Finset (Finset α))
    (hMC_up : ∀ F G : Finset α, F ∈ MC → M.IsFlat G → F ⊆ G → G ∈ MC)
    (hMC_mod : ∀ F₁ ∈ MC, ∀ F₂ ∈ MC,
      M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) → F₁ ∩ F₂ ∈ MC) :
    FinMatroid (Option α) where
  rk S :=
    if none ∈ S then
      if M.cl (stripOpt S) ∈ MC then M.rk (stripOpt S) else M.rk (stripOpt S) + 1
    else M.rk (stripOpt S)
  rk_le_card S := by
    have hc := stripOpt_card S
    have hle := M.rk_le_card (stripOpt S)
    by_cases hn : none ∈ S <;> simp only [hn, ↓reduceIte] at hc ⊢
    · split_ifs <;> omega
    · omega
  rk_mono S T hST := by
    have hsub : stripOpt S ⊆ stripOpt T := stripOpt_mono hST
    have hle : M.rk (stripOpt S) ≤ M.rk (stripOpt T) := M.rk_mono hsub
    by_cases hnS : none ∈ S
    · have hnT : none ∈ T := hST hnS
      simp only [hnS, hnT, ↓reduceIte]
      by_cases hS_mc : M.cl (stripOpt S) ∈ MC
      · have hcl_sub : M.cl (stripOpt S) ⊆ M.cl (stripOpt T) :=
          M.cl_subset_of_isFlat (M.isFlat_cl _) (hsub.trans (M.subset_cl _))
        have hT_mc : M.cl (stripOpt T) ∈ MC := hMC_up _ _ hS_mc (M.isFlat_cl _) hcl_sub
        simp only [hS_mc, hT_mc, ↓reduceIte]
        exact hle
      · simp only [hS_mc, ↓reduceIte]
        by_cases hT_mc : M.cl (stripOpt T) ∈ MC
        · simp only [hT_mc, ↓reduceIte]
          have hcl_sub : M.cl (stripOpt S) ⊆ M.cl (stripOpt T) :=
            M.cl_subset_of_isFlat (M.isFlat_cl _) (hsub.trans (M.subset_cl _))
          have hne : M.cl (stripOpt S) ≠ M.cl (stripOpt T) := fun h => hS_mc (h ▸ hT_mc)
          have hlt := M.rk_lt_of_ssubset (M.isFlat_cl _)
            (Finset.ssubset_iff_subset_ne.mpr ⟨hcl_sub, hne⟩)
          rw [M.rk_cl, M.rk_cl] at hlt
          omega
        · simp only [hT_mc, ↓reduceIte]; omega
    · simp only [hnS, ↓reduceIte]
      by_cases hnT : none ∈ T
      · simp only [hnT, ↓reduceIte]; split_ifs <;> omega
      · simp only [hnT, ↓reduceIte]; exact hle
  rk_submod S T := by
    set A := stripOpt S
    set B := stripOpt T
    have hsu : stripOpt (S ∪ T) = A ∪ B := stripOpt_union S T
    have hsi : stripOpt (S ∩ T) = A ∩ B := stripOpt_inter S T
    have hbase := M.rk_submod A B
    rw [hsu, hsi]
    by_cases hnS : none ∈ S <;> by_cases hnT : none ∈ T
    · have hnu : none ∈ S ∪ T := Finset.mem_union_left T hnS
      have hni : none ∈ S ∩ T := Finset.mem_inter.mpr ⟨hnS, hnT⟩
      simp only [hnS, hnT, hnu, hni, ↓reduceIte]
      by_cases hA : M.cl A ∈ MC <;> by_cases hB : M.cl B ∈ MC
      · have hU : M.cl (A ∪ B) ∈ MC := hMC_up _ _ hA (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_left.trans (M.subset_cl _)))
        simp only [hA, hB, hU, ↓reduceIte]
        by_cases hI : M.cl (A ∩ B) ∈ MC
        · simp only [hI, ↓reduceIte]; exact hbase
        · simp only [hI, ↓reduceIte]
          by_contra hgt
          have heq : M.rk (A ∪ B) + M.rk (A ∩ B) = M.rk A + M.rk B := by omega
          let F₁ := M.cl A
          let F₂ := M.cl B
          have hrU : M.rk (F₁ ∪ F₂) = M.rk (A ∪ B) := by
            have h1 : A ∪ B ⊆ F₁ ∪ F₂ := Finset.union_subset_union (M.subset_cl A) (M.subset_cl B)
            have h2 : F₁ ∪ F₂ ⊆ M.cl (A ∪ B) := Finset.union_subset
              (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_left.trans (M.subset_cl _)))
              (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_right.trans (M.subset_cl _)))
            have hle1 := M.rk_mono h1
            have hle2 := M.rk_mono h2
            rw [M.rk_cl] at hle2
            omega
          have hsubI : A ∩ B ⊆ F₁ ∩ F₂ := Finset.inter_subset_inter (M.subset_cl A) (M.subset_cl B)
          have hleI : M.rk (A ∩ B) ≤ M.rk (F₁ ∩ F₂) := M.rk_mono hsubI
          have hsubF := M.rk_submod F₁ F₂
          rw [M.rk_cl, M.rk_cl, hrU] at hsubF
          have hrI : M.rk (F₁ ∩ F₂) = M.rk (A ∩ B) := by omega
          have hmodF : M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) := by
            rw [M.rk_cl, M.rk_cl, hrU, hrI]; omega
          have hFinter_mc : F₁ ∩ F₂ ∈ MC := hMC_mod F₁ hA F₂ hB hmodF
          have hcl_eq : M.cl (A ∩ B) = F₁ ∩ F₂ :=
            M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
              (M.cl_subset_of_isFlat (M.isFlat_inter (M.isFlat_cl _) (M.isFlat_cl _)) hsubI)
              (by rw [M.rk_cl, hrI])
          exact hI (hcl_eq.symm ▸ hFinter_mc)
      · have hU : M.cl (A ∪ B) ∈ MC := hMC_up _ _ hA (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_left.trans (M.subset_cl _)))
        simp only [hA, hB, hU, ↓reduceIte]
        split_ifs <;> omega
      · have hU : M.cl (A ∪ B) ∈ MC := hMC_up _ _ hB (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_right.trans (M.subset_cl _)))
        simp only [hA, hB, hU, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hA, hB, ↓reduceIte]
        split_ifs <;> omega
    · have hnu : none ∈ S ∪ T := Finset.mem_union_left T hnS
      have hni : none ∉ S ∩ T := fun h => hnT (Finset.mem_inter.mp h).2
      simp only [hnS, hnT, hnu, hni, ↓reduceIte]
      by_cases hA : M.cl A ∈ MC
      · have hU : M.cl (A ∪ B) ∈ MC := hMC_up _ _ hA (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_left.trans (M.subset_cl _)))
        simp only [hA, hU, ↓reduceIte]; omega
      · simp only [hA, ↓reduceIte]; split_ifs <;> omega
    · have hnu : none ∈ S ∪ T := Finset.mem_union_right S hnT
      have hni : none ∉ S ∩ T := fun h => hnS (Finset.mem_inter.mp h).1
      simp only [hnS, hnT, hnu, hni, ↓reduceIte]
      by_cases hB : M.cl B ∈ MC
      · have hU : M.cl (A ∪ B) ∈ MC := hMC_up _ _ hB (M.isFlat_cl _)
          (M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.subset_union_right.trans (M.subset_cl _)))
        simp only [hB, hU, ↓reduceIte]; omega
      · simp only [hB, ↓reduceIte]; split_ifs <;> omega
    · have hnu : none ∉ S ∪ T := fun h => by
        rcases Finset.mem_union.mp h with h | h <;> contradiction
      have hni : none ∉ S ∩ T := fun h => hnS (Finset.mem_inter.mp h).1
      simp only [hnS, hnT, hnu, hni, ↓reduceIte]
      exact hbase

lemma crapoExt_isSimple (M : FinMatroid α) (hS : M.IsSimple) (MC : Finset (Finset α))
    (hMC_up : ∀ F G : Finset α, F ∈ MC → M.IsFlat G → F ⊆ G → G ∈ MC)
    (hMC_mod : ∀ F₁ ∈ MC, ∀ F₂ ∈ MC,
      M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) → F₁ ∩ F₂ ∈ MC)
    (hMC_rk2 : ∀ F ∈ MC, 2 ≤ M.rk F) :
    (crapoExt M MC hMC_up hMC_mod).IsSimple := by
  intro S hcard
  have hc := stripOpt_card S
  change (if none ∈ S then
    if M.cl (stripOpt S) ∈ MC then M.rk (stripOpt S) else M.rk (stripOpt S) + 1
    else M.rk (stripOpt S)) = S.card
  by_cases hn : none ∈ S
  · simp only [hn, ↓reduceIte] at hc ⊢
    have hnot : M.cl (stripOpt S) ∉ MC := fun hmem => by
      have h2 := hMC_rk2 _ hmem
      rw [M.rk_cl] at h2
      have := M.rk_le_card (stripOpt S)
      omega
    simp only [hnot, ↓reduceIte]
    rw [hS (stripOpt S) (by omega)]
    omega
  · simp only [hn, ↓reduceIte, add_zero] at hc ⊢
    rw [hS (stripOpt S) (by omega), hc]

lemma crapoExt_rank (M : FinMatroid α) (MC : Finset (Finset α))
    (hMC_up : ∀ F G : Finset α, F ∈ MC → M.IsFlat G → F ⊆ G → G ∈ MC)
    (hMC_mod : ∀ F₁ ∈ MC, ∀ F₂ ∈ MC,
      M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) → F₁ ∩ F₂ ∈ MC)
    (huniv : Finset.univ ∈ MC) :
    (crapoExt M MC hMC_up hMC_mod).rank = M.rank := by
  change (if none ∈ (Finset.univ : Finset (Option α)) then
    if M.cl (stripOpt Finset.univ) ∈ MC then M.rk (stripOpt Finset.univ)
    else M.rk (stripOpt Finset.univ) + 1
    else M.rk (stripOpt Finset.univ)) = M.rank
  have hcl : M.cl Finset.univ = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) (M.subset_cl _)
  simp [stripOpt_univ, hcl, huniv, FinMatroid.rank]

/-- Deleting `none` from `crapoExt M MC` recovers a matroid flat-isomorphic to `M`,
hence with identical `zPoly`. -/
lemma crapoExt_del_zPoly (M : FinMatroid α) (MC : Finset (Finset α))
    (hMC_up : ∀ F G : Finset α, F ∈ MC → M.IsFlat G → F ⊆ G → G ∈ MC)
    (hMC_mod : ∀ F₁ ∈ MC, ∀ F₂ ∈ MC,
      M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) → F₁ ∩ F₂ ∈ MC) :
    (del (crapoExt M MC hMC_up hMC_mod) none).zPoly = M.zPoly := by
  let M' := crapoExt M MC hMC_up hMC_mod
  let lift : α ↪ {z : Option α // z ≠ none} :=
    ⟨fun x => ⟨some x, Option.some_ne_none x⟩, fun _ _ h => Option.some.inj (congrArg Subtype.val h)⟩
  have hlift : ∀ x : α, lift x = ⟨some x, Option.some_ne_none x⟩ := fun _ => rfl
  let toA : Finset {z : Option α // z ≠ none} → Finset α :=
    fun S => stripOpt (embDel none S)
  let fromA : Finset α → Finset {z : Option α // z ≠ none} :=
    fun A => A.map lift
  have hto_from : ∀ A : Finset α, toA (fromA A) = A := by
    intro A; ext x
    simp [toA, fromA, stripOpt, embDel, hlift]
  have hfrom_to : ∀ S : Finset {z : Option α // z ≠ none}, fromA (toA S) = S := by
    intro S; ext ⟨z, hz⟩
    cases z with
    | none => exact (hz rfl).elim
    | some x => simp [toA, fromA, stripOpt, embDel, hlift]
  have hrk_eq : ∀ S : Finset {z : Option α // z ≠ none}, (del M' none).rk S = M.rk (toA S) := by
    intro S
    change M'.rk (embDel none S) = M.rk (stripOpt (embDel none S))
    have hnot : none ∉ embDel none S := notMem_embDel none S
    simp [M', crapoExt, hnot]
  have hrk_sing : ∀ x : α, (del M' none).rk {lift x} = M.rk {x} := by
    intro x
    rw [hrk_eq]
    congr 1; ext y
    simp [toA, stripOpt, embDel, hlift]
  let e : FlatIso (del M' none) M :=
    { toFun := toA
      invFun := fromA
      toFun_isFlat := fun S hS x hx => by
        have hx' : lift x ∉ S := fun h => hx (by
          rw [← hfrom_to S] at h
          simpa [fromA, hlift] using h)
        have hlt := hS (lift x) hx'
        rw [hrk_eq S, hrk_eq (insert (lift x) S)] at hlt
        have hins : toA (insert (lift x) S) = insert x (toA S) := by
          ext y; simp [toA, stripOpt, embDel, hlift]
        rwa [hins] at hlt
      invFun_isFlat := fun A hA z hz => by
        rcases z with ⟨z, hz_ne⟩
        cases z with
        | none => exact (hz_ne rfl).elim
        | some x =>
          have hxA : x ∉ A := fun h => hz (by
            simpa [fromA, hlift] using h)
          rw [hrk_eq (fromA A), hrk_eq (insert ⟨some x, hz_ne⟩ (fromA A)), hto_from A]
          have hins : toA (insert ⟨some x, hz_ne⟩ (fromA A)) = insert x A := by
            ext y; simp [toA, fromA, stripOpt, embDel, hlift]
          rw [hins]; exact hA x hxA
      left_inv := fun S _ => hfrom_to S
      right_inv := fun A _ => hto_from A
      subset_iff := fun S T _ _ => by
        constructor
        · intro hsub x hx
          have hxS : lift x ∈ S := by
            rw [← hfrom_to S]; simpa [fromA, hlift] using hx
          have hxT : lift x ∈ T := hsub hxS
          rw [← hfrom_to T] at hxT
          simpa [fromA, hlift] using hxT
        · intro hsub z hz
          rw [← hfrom_to S] at hz; rw [← hfrom_to T]
          exact Finset.map_subset_map.mpr hsub hz
      rk_eq := fun S _ => (hrk_eq S).symm
      map_bot := by
        ext x
        simp only [toA, stripOpt, embDel, FinMatroid.botFlat, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨z, hz⟩, h0, hzx⟩
          cases z with
          | none => exact (hz rfl).elim
          | some a =>
            cases Option.some.inj hzx
            rwa [← hrk_sing x]
        · intro h0
          exact ⟨lift x, by rwa [hrk_sing x], rfl⟩
      map_top := by
        ext x
        simp only [toA, stripOpt, embDel, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coeFn_mk, iff_true]
        exact ⟨lift x, rfl⟩ }
  exact e.zPoly_eq.symm

/-- If every hyperplane of a simple rank-5 matroid `M'` survives deletion of `e`
(`M'.rk (H.erase e) = 4`), then `z₁(del M' e) = z₁(M')`. -/
lemma z1_del_eq_of_hyps_survive {β : Type*} [Fintype β] [DecidableEq β]
    (M' : FinMatroid β) (hS' : M'.IsSimple) (hr' : M'.rank = 5) (e : β)
    (hnc : M'.rk (Finset.univ.erase e) = 5)
    (hsurv : ∀ H ∈ M'.flats.filter (fun H => M'.rk H = 4), M'.rk (H.erase e) = 4) :
    (del M' e).zPoly.coeff 1 = M'.zPoly.coeff 1 := by
  have hS_del : (del M' e).IsSimple := del_isSimple M' e hS'
  have hr_del : (del M' e).rank = 5 := by rw [del_rank, hnc]
  rw [simple_rank5_z1_eq (del M' e) hS_del hr_del, simple_rank5_z1_eq M' hS' hr']
  congr 1
  symm
  refine Finset.card_bij (fun H _ => restrictDel e H) ?_ ?_ ?_
  · intro H hH
    have hh := Finset.mem_filter.mp hH
    have hs := hsurv H hH
    refine Finset.mem_filter.mpr ⟨((del M' e).mem_flats_iff).mpr
      (del_isFlat_restrict M' e ((M'.mem_flats_iff).mp hh.1) (by omega)), ?_⟩
    change M'.rk (embDel e (restrictDel e H)) = 4
    rw [embDel_restrictDel, hs]
  · intro H₁ hH₁ H₂ hH₂ heq
    have hh1 := Finset.mem_filter.mp hH₁
    have hh2 := Finset.mem_filter.mp hH₂
    have hs1 := hsurv H₁ hH₁
    have hs2 := hsurv H₂ hH₂
    have her : H₁.erase e = H₂.erase e := by
      rw [← embDel_restrictDel e H₁, ← embDel_restrictDel e H₂, heq]
    have hc1 : M'.cl (H₁.erase e) = H₁ := M'.eq_of_subset_of_rk_eq (M'.isFlat_cl _)
      (M'.cl_subset_of_isFlat ((M'.mem_flats_iff).mp hh1.1) (Finset.erase_subset e H₁))
      (by rw [M'.rk_cl, hs1, hh1.2])
    have hc2 : M'.cl (H₂.erase e) = H₂ := M'.eq_of_subset_of_rk_eq (M'.isFlat_cl _)
      (M'.cl_subset_of_isFlat ((M'.mem_flats_iff).mp hh2.1) (Finset.erase_subset e H₂))
      (by rw [M'.rk_cl, hs2, hh2.2])
    rw [← hc1, ← hc2, her]
  · intro H' hH'
    have hh' := Finset.mem_filter.mp hH'
    refine ⟨M'.cl (embDel e H'), ?_, cl_embDel_restrict M' e ((del M' e).mem_flats_iff.mp hh'.1)⟩
    exact Finset.mem_filter.mpr ⟨(M'.mem_flats_iff).mpr (M'.isFlat_cl _), by rw [M'.rk_cl]; exact hh'.2⟩

/-! ### 2. Structural Properties (a)–(e) and Modular-Cut Proof for `M̃` -/

/-- `ℒ₁*`: lines `L ⊆ S₁` with `rk (L ∪ S₂) = 4`. -/
noncomputable def starLines (M : FinMatroid α) (S₁ S₂ : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun L => L ⊆ S₁ ∧ M.rk L = 2 ∧ M.rk (L ∪ S₂) = 4)

lemma mem_starLines_iff (M : FinMatroid α) {S₁ S₂ L : Finset α} :
    L ∈ starLines M S₁ S₂ ↔ M.IsFlat L ∧ L ⊆ S₁ ∧ M.rk L = 2 ∧ M.rk (L ∪ S₂) = 4 := by
  simp [starLines, M.mem_flats_iff]

/-- **(a) Pairwise disjointness:** distinct lines in `ℒ₁*` are disjoint. -/
private lemma starLines_disjoint (M : FinMatroid α) (hr : M.rank = 5)
    {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
    (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
    (hu : S₁ ∪ S₂ = Finset.univ) (hi : S₁ ∩ S₂ = ∅)
    {L L' : Finset α} (hL : L ∈ starLines M S₁ S₂) (hL' : L' ∈ starLines M S₁ S₂) (hne : L ≠ L') :
    L ∩ L' = ∅ := by
  have hl := (mem_starLines_iff M).mp hL
  have hl' := (mem_starLines_iff M).mp hL'
  by_contra hne_emp
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
  have hxL : x ∈ L := (Finset.mem_inter.mp hx).1
  have hxL' : x ∈ L' := (Finset.mem_inter.mp hx).2
  let H := M.cl (L ∪ S₂)
  let H' := M.cl (L' ∪ S₂)
  have hH_rk : M.rk H = 4 := by rw [M.rk_cl, hl.2.2.2]
  have hH'_rk : M.rk H' = 4 := by rw [M.rk_cl, hl'.2.2.2]
  have hHH'_ne : H ≠ H' := by
    intro heq
    have hL'H : L' ⊆ H := heq ▸ (Finset.subset_union_left.trans (M.subset_cl _))
    have hLL'_rk : M.rk (L ∪ L') = 3 := by
      have hss : L ⊂ L ∪ L' := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => hne (M.eq_of_subset_of_rk_eq hl'.1
          (by rw [h]; exact Finset.subset_union_right) (by omega)).symm⟩
      have hlt := M.rk_lt_of_ssubset hl.1 hss
      have hle : M.rk (L ∪ L') ≤ 3 := hr1 ▸ M.rk_mono (Finset.union_subset hl.2.1 hl'.2.1)
      omega
    have hcl_S1 : M.cl (L ∪ L') = S₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hS1 (Finset.union_subset hl.2.1 hl'.2.1)) (by rw [M.rk_cl, hLL'_rk, hr1])
    have hS1H : S₁ ⊆ H := hcl_S1 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
      (Finset.union_subset (Finset.subset_union_left.trans (M.subset_cl _)) hL'H)
    have hS2H : S₂ ⊆ H := Finset.subset_union_right.trans (M.subset_cl _)
    have hunivH : Finset.univ ⊆ H := hu ▸ Finset.union_subset hS1H hS2H
    have := M.rk_mono hunivH; change M.rank ≤ M.rk H at this; omega
  have hinter_rk : M.rk (H ∩ H') ≤ 3 := by
    have hne_i : H ∩ H' ≠ H := fun h => hHH'_ne (M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (h ▸ Finset.inter_subset_right) (by rw [hH_rk, hH'_rk]))
    have hlt := M.rk_lt_of_ssubset (M.isFlat_inter (M.isFlat_cl _) (M.isFlat_cl _))
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_i⟩)
    change M.rk (H ∩ H') < M.rk H at hlt
    omega
  have hsub : insert x S₂ ⊆ H ∩ H' :=
    Finset.insert_subset
      (Finset.mem_inter.mpr ⟨M.subset_cl _ (Finset.mem_union_left S₂ hxL),
        M.subset_cl _ (Finset.mem_union_left S₂ hxL')⟩)
      (Finset.subset_inter (Finset.subset_union_right.trans (M.subset_cl _))
        (Finset.subset_union_right.trans (M.subset_cl _)))
  have hxnotS2 : x ∉ S₂ := fun hx2 =>
    Finset.notMem_empty x (hi ▸ Finset.mem_inter.mpr ⟨hl.2.1 hxL, hx2⟩)
  have hltS2 := hS2 x hxnotS2
  have hle := M.rk_mono hsub
  omega

/-- **(b) Rank-3 joins:** For `L₁ ∈ ℒ₁*` and `L₂ ∈ ℒ₂*`, `rk (L₁ ∪ L₂) = 3`. -/
private lemma starLines_join_rk3 (M : FinMatroid α) (hr : M.rank = 5)
    {S₁ S₂ : Finset α} (_hS1 : M.IsFlat S₁) (_hS2 : M.IsFlat S₂)
    (_hr1 : M.rk S₁ = 3) (_hr2 : M.rk S₂ = 3)
    (hu : S₁ ∪ S₂ = Finset.univ) (hi : S₁ ∩ S₂ = ∅)
    {L₁ L₂ : Finset α} (hL₁ : L₁ ∈ starLines M S₁ S₂) (hL₂ : L₂ ∈ starLines M S₂ S₁) :
    M.rk (L₁ ∪ L₂) = 3 := by
  have hl1 := (mem_starLines_iff M).mp hL₁
  have hl2 := (mem_starLines_iff M).mp hL₂
  let H₁ := M.cl (L₁ ∪ S₂)
  let H₂ := M.cl (S₁ ∪ L₂)
  have hH1_rk : M.rk H₁ = 4 := by rw [M.rk_cl, hl1.2.2.2]
  have hH2_rk : M.rk H₂ = 4 := by
    rw [M.rk_cl, Finset.union_comm]; exact hl2.2.2.2
  have hne : H₁ ≠ H₂ := by
    intro heq
    have hS1H : S₁ ⊆ H₁ := heq ▸ (Finset.subset_union_left.trans (M.subset_cl _))
    have hS2H : S₂ ⊆ H₁ := Finset.subset_union_right.trans (M.subset_cl _)
    have := M.rk_mono (hu ▸ Finset.union_subset hS1H hS2H)
    change M.rank ≤ M.rk H₁ at this; omega
  have hinter_rk : M.rk (H₁ ∩ H₂) ≤ 3 := by
    have hne_i : H₁ ∩ H₂ ≠ H₁ := fun h => hne (M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (h ▸ Finset.inter_subset_right) (by rw [hH1_rk, hH2_rk]))
    have hlt := M.rk_lt_of_ssubset (M.isFlat_inter (M.isFlat_cl _) (M.isFlat_cl _))
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_i⟩)
    change M.rk (H₁ ∩ H₂) < M.rk H₁ at hlt
    omega
  have hsub : L₁ ∪ L₂ ⊆ H₁ ∩ H₂ := Finset.subset_inter
    (Finset.union_subset (Finset.subset_union_left.trans (M.subset_cl _))
      (hl2.2.1.trans (Finset.subset_union_right.trans (M.subset_cl _))))
    (Finset.union_subset (hl1.2.1.trans (Finset.subset_union_left.trans (M.subset_cl _)))
      (Finset.subset_union_right.trans (M.subset_cl _)))
  have hle3 : M.rk (L₁ ∪ L₂) ≤ 3 := le_trans (M.rk_mono hsub) hinter_rk
  have hL2_ne : L₂.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hl2; omega
  obtain ⟨y, hy⟩ := hL2_ne
  have hynotL1 : y ∉ L₁ := fun hy1 =>
    Finset.notMem_empty y (hi ▸ Finset.mem_inter.mpr ⟨hl1.2.1 hy1, hl2.2.1 hy⟩)
  have hge3 : 3 ≤ M.rk (L₁ ∪ L₂) := by
    have hlt := hl1.1 y hynotL1
    have hsuby : insert y L₁ ⊆ L₁ ∪ L₂ :=
      Finset.insert_subset (Finset.mem_union_right L₁ hy) Finset.subset_union_left
    have := M.rk_mono hsuby; omega
  omega

/-- **(c) Hyperplane absorption:** If hyperplane `H` contains `S₁` and meets `L₂ ∈ ℒ₂*`,
then `L₂ ⊆ H`. -/
private lemma hyp_absorb_starLine (M : FinMatroid α)
    {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hr1 : M.rk S₁ = 3)
    (hi : S₁ ∩ S₂ = ∅)
    {H L₂ : Finset α} (hH : M.IsFlat H) (hrH : M.rk H = 4) (hS1H : S₁ ⊆ H)
    (hL₂ : L₂ ∈ starLines M S₂ S₁) (hmeet : (H ∩ L₂).Nonempty) :
    L₂ ⊆ H := by
  have hl2 := (mem_starLines_iff M).mp hL₂
  obtain ⟨y, hy⟩ := hmeet
  have hyH : y ∈ H := (Finset.mem_inter.mp hy).1
  have hyL2 : y ∈ L₂ := (Finset.mem_inter.mp hy).2
  have hynotS1 : y ∉ S₁ := fun hy1 =>
    Finset.notMem_empty y (hi ▸ Finset.mem_inter.mpr ⟨hy1, hl2.2.1 hyL2⟩)
  have hr_ins : M.rk (insert y S₁) = 4 := by
    have hlt := hS1 y hynotS1
    have hle := M.rk_insert_le_add_one S₁ y
    omega
  have hcl_eq1 : M.cl (insert y S₁) = H := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
    (M.cl_subset_of_isFlat hH (Finset.insert_subset hyH hS1H)) (by rw [M.rk_cl, hr_ins, hrH])
  have hcl_eq2 : M.cl (insert y S₁) = M.cl (L₂ ∪ S₁) := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
    (M.cl_subset_of_isFlat (M.isFlat_cl _)
      (Finset.insert_subset (M.subset_cl _ (Finset.mem_union_left S₁ hyL2))
        (Finset.subset_union_right.trans (M.subset_cl _))))
    (by rw [M.rk_cl, M.rk_cl, hr_ins, hl2.2.2.2])
  rw [← hcl_eq1, hcl_eq2]
  exact Finset.subset_union_left.trans (M.subset_cl _)

/-- **(d) Hyperplanes in `M̃`:** If hyperplane `H` contains `L₁ ∈ ℒ₁*`, then `S₁ ⊆ H ∨ S₂ ⊆ H`. -/
private lemma hyp_above_starLine (M : FinMatroid α)
    {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hr1 : M.rk S₁ = 3)
    (hu : S₁ ∪ S₂ = Finset.univ)
    {H L₁ : Finset α} (hH : M.IsFlat H) (hrH : M.rk H = 4)
    (hL₁ : L₁ ∈ starLines M S₁ S₂) (hL1H : L₁ ⊆ H) :
    S₁ ⊆ H ∨ S₂ ⊆ H := by
  have hl1 := (mem_starLines_iff M).mp hL₁
  by_cases h1 : S₁ ⊆ H
  · exact Or.inl h1
  · right
    have hHS1_eq : H ∩ S₁ = L₁ := by
      have hsub : L₁ ⊆ H ∩ S₁ := Finset.subset_inter hL1H hl1.2.1
      have hne : H ∩ S₁ ≠ S₁ := fun h => h1 (h ▸ Finset.inter_subset_left)
      have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hH hS1)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩)
      have hge := M.rk_mono hsub
      exact (M.eq_of_subset_of_rk_eq hl1.1 hsub (by omega)).symm
    have hH_sub : H ⊆ M.cl (L₁ ∪ S₂) := by
      intro x hxH
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with hx1 | hx2
      · have hxL1 : x ∈ L₁ := hHS1_eq ▸ Finset.mem_inter.mpr ⟨hxH, hx1⟩
        exact M.subset_cl _ (Finset.mem_union_left S₂ hxL1)
      · exact M.subset_cl _ (Finset.mem_union_right L₁ hx2)
    have hHeq : H = M.cl (L₁ ∪ S₂) := M.eq_of_subset_of_rk_eq hH hH_sub
      (by rw [M.rk_cl, hrH, hl1.2.2.2])
    rw [hHeq]
    exact Finset.subset_union_right.trans (M.subset_cl _)

/-- **(e) Planes above `L₁ ∈ ℒ₁*`:** For any plane `P ≠ S₁` containing `L₁ ∈ ℒ₁*`,
1. `P ∩ S₁ = L₁`;
2. `rk (P ∩ S₂) = 2 → P ∩ S₂ ∈ ℒ₂*`;
3. `L₂ ∈ ℒ₂* → (P ∩ L₂).Nonempty → L₂ ⊆ P ∧ P = cl (L₁ ∪ L₂)`. -/
private lemma plane_above_starLine (M : FinMatroid α) (hr : M.rank = 5)
    {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
    (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
    (hu : S₁ ∪ S₂ = Finset.univ) (hi : S₁ ∩ S₂ = ∅)
    {P L₁ : Finset α} (hP : M.IsFlat P) (hrP : M.rk P = 3)
    (hL₁ : L₁ ∈ starLines M S₁ S₂) (hL1P : L₁ ⊆ P) (hneS1 : P ≠ S₁) :
    P ∩ S₁ = L₁ ∧
    (M.rk (P ∩ S₂) = 2 → P ∩ S₂ ∈ starLines M S₂ S₁) ∧
    (∀ L₂ ∈ starLines M S₂ S₁, (P ∩ L₂).Nonempty → L₂ ⊆ P ∧ P = M.cl (L₁ ∪ L₂)) := by
  have hl1 := (mem_starLines_iff M).mp hL₁
  have hPS1 : P ∩ S₁ = L₁ := by
    have hsub : L₁ ⊆ P ∩ S₁ := Finset.subset_inter hL1P hl1.2.1
    have hne : P ∩ S₁ ≠ S₁ := fun h => hneS1 (M.eq_of_subset_of_rk_eq hS1
      (h ▸ Finset.inter_subset_left) (by omega)).symm
    have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hP hS1)
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩)
    have hge := M.rk_mono hsub
    exact (M.eq_of_subset_of_rk_eq hl1.1 hsub (by omega)).symm
  refine ⟨hPS1, ?_, ?_⟩
  · intro hr2P
    have hne_sdiff : (S₁ \ L₁).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have := M.rk_mono h; omega
    obtain ⟨x, hx⟩ := hne_sdiff
    have hxS1 : x ∈ S₁ := (Finset.mem_sdiff.mp hx).1
    have hxnotL1 : x ∉ L₁ := (Finset.mem_sdiff.mp hx).2
    have hcl_S1 : M.cl (insert x L₁) = S₁ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hS1 (Finset.insert_subset hxS1 hl1.2.1))
      (by rw [rk_cl_insert_eq_succ M hl1.1 hxnotL1, hl1.2.2.1, hr1])
    have hsubU : (P ∩ S₂) ∪ S₁ ⊆ M.cl (insert x P) := by
      refine Finset.union_subset
        (Finset.inter_subset_left.trans ((Finset.subset_insert x P).trans (M.subset_cl _))) ?_
      rw [← hcl_S1]
      exact M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x P))
          (hL1P.trans ((Finset.subset_insert x P).trans (M.subset_cl _))))
    have hle4 : M.rk ((P ∩ S₂) ∪ S₁) ≤ 4 := by
      have h1 := M.rk_mono hsubU
      rw [M.rk_cl] at h1
      have h2 := M.rk_insert_le_add_one P x
      omega
    have hneP2 : (P ∩ S₂).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hr2P; omega
    obtain ⟨y, hy⟩ := hneP2
    have hynotS1 : y ∉ S₁ := fun hy1 =>
      Finset.notMem_empty y (hi ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy).2⟩)
    have hge4 : 4 ≤ M.rk ((P ∩ S₂) ∪ S₁) := by
      have hlt := hS1 y hynotS1
      have hsuby : insert y S₁ ⊆ (P ∩ S₂) ∪ S₁ :=
        Finset.insert_subset (Finset.mem_union_left S₁ hy) Finset.subset_union_right
      have := M.rk_mono hsuby; omega
    exact (mem_starLines_iff M).mpr ⟨M.isFlat_inter hP hS2, Finset.inter_subset_right, hr2P, by omega⟩
  · intro L₂ hL₂ hmeet
    have hl2 := (mem_starLines_iff M).mp hL₂
    obtain ⟨y, hy⟩ := hmeet
    have hyP : y ∈ P := (Finset.mem_inter.mp hy).1
    have hyL2 : y ∈ L₂ := (Finset.mem_inter.mp hy).2
    have hynotL1 : y ∉ L₁ := fun hy1 =>
      Finset.notMem_empty y (hi ▸ Finset.mem_inter.mpr ⟨hl1.2.1 hy1, hl2.2.1 hyL2⟩)
    have hr3 := starLines_join_rk3 M hr hS1 hS2 hr1 hr2 hu hi hL₁ hL₂
    have hr_ins : M.rk (insert y L₁) = 3 := by
      have hlt := hl1.1 y hynotL1
      have hle := M.rk_insert_le_add_one L₁ y
      omega
    have hcl1 : M.cl (insert y L₁) = P := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat hP (Finset.insert_subset hyP hL1P)) (by rw [M.rk_cl, hr_ins, hrP])
    have hcl2 : M.cl (insert y L₁) = M.cl (L₁ ∪ L₂) := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
      (M.cl_subset_of_isFlat (M.isFlat_cl _)
        (Finset.insert_subset (M.subset_cl _ (Finset.mem_union_right L₁ hyL2))
          (Finset.subset_union_left.trans (M.subset_cl _))))
      (by rw [M.rk_cl, M.rk_cl, hr_ins, hr3])
    have hPeq : P = M.cl (L₁ ∪ L₂) := hcl1.symm.trans hcl2
    exact ⟨hPeq ▸ (Finset.subset_union_right.trans (M.subset_cl _)), hPeq⟩

/-- **Section 5.2 Case 2 (Disjoint Two-Plane Union):** If `M` is simple of rank 5 with two
disjoint rank-3 flats `S_A, S_B` covering `univ`, then `0 ≤ Δ₅(M)`. -/
theorem simple_rank5_disjoint_twoPlane_disc_nonneg (M : FinMatroid α) (hS : M.IsSimple)
    (hr : M.rank = 5) {S_A S_B : Finset α}
    (hSA : M.IsFlat S_A) (hSB : M.IsFlat S_B)
    (hrA : M.rk S_A = 3) (hrB : M.rk S_B = 3)
    (hu : S_A ∪ S_B = Finset.univ) (hi : S_A ∩ S_B = ∅) :
    0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  have hu' : S_B ∪ S_A = Finset.univ := by rw [Finset.union_comm]; exact hu
  have hi' : S_B ∩ S_A = ∅ := by rw [Finset.inter_comm]; exact hi
  let LAstar := starLines M S_A S_B
  let LBstar := starLines M S_B S_A
  let MC : Finset (Finset α) := M.flats.filter (fun F =>
    S_A ⊆ F ∨ S_B ⊆ F ∨ (∃ L ∈ LAstar, L ⊆ F) ∨ (∃ L ∈ LBstar, L ⊆ F))
  have hmem_MC : ∀ F : Finset α, F ∈ MC ↔
      M.IsFlat F ∧ (S_A ⊆ F ∨ S_B ⊆ F ∨ (∃ L ∈ LAstar, L ⊆ F) ∨ (∃ L ∈ LBstar, L ⊆ F)) := by
    intro F; simp [MC, M.mem_flats_iff]
  have hMC_up : ∀ F G : Finset α, F ∈ MC → M.IsFlat G → F ⊆ G → G ∈ MC := by
    intro F G hF hG hFG
    rw [hmem_MC] at hF ⊢
    refine ⟨hG, ?_⟩
    rcases hF.2 with h | h | ⟨L, hL, hLF⟩ | ⟨L, hL, hLF⟩
    · exact Or.inl (h.trans hFG)
    · exact Or.inr (Or.inl (h.trans hFG))
    · exact Or.inr (Or.inr (Or.inl ⟨L, hL, hLF.trans hFG⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨L, hL, hLF.trans hFG⟩))
  have hMC_rk2 : ∀ F ∈ MC, 2 ≤ M.rk F := by
    intro F hF
    rw [hmem_MC] at hF
    rcases hF.2 with h | h | ⟨L, hL, hLF⟩ | ⟨L, hL, hLF⟩
    · have := M.rk_mono h; omega
    · have := M.rk_mono h; omega
    · have := M.rk_mono hLF; have := ((mem_starLines_iff M).mp hL).2.2.1; omega
    · have := M.rk_mono hLF; have := ((mem_starLines_iff M).mp hL).2.2.1; omega
  have hMC_hyp_d : ∀ H ∈ MC, M.rk H = 4 → S_A ⊆ H ∨ S_B ⊆ H := by
    intro H hH hrH
    rw [hmem_MC] at hH
    rcases hH.2 with h | h | ⟨L, hL, hLH⟩ | ⟨L, hL, hLH⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact hyp_above_starLine M hSA hrA hu hH.1 hrH hL hLH
    · exact (hyp_above_starLine M hSB hrB hu' hH.1 hrH hL hLH).symm
  -- Symmetric helper for rank `(3, 2)` impossibility when `F₂ = L_A ∈ LAstar`.
  have hno_32_aux : ∀ {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
      (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
      (hu12 : S₁ ∪ S₂ = Finset.univ) (hi12 : S₁ ∩ S₂ = ∅)
      {F₁ L₁ : Finset α},
      M.IsFlat F₁ → M.rk F₁ = 3 →
      (S₁ ⊆ F₁ ∨ S₂ ⊆ F₁ ∨ (∃ L ∈ starLines M S₁ S₂, L ⊆ F₁) ∨ (∃ L ∈ starLines M S₂ S₁, L ⊆ F₁)) →
      L₁ ∈ starLines M S₁ S₂ → ¬ (L₁ ⊆ F₁) →
      M.rk F₁ + M.rk L₁ = M.rk (F₁ ∪ L₁) + M.rk (F₁ ∩ L₁) → False := by
    intro S₁ S₂ hS1 hS2 hr1 hr2 hu12 hi12 F₁ L₁ hF1 hrF1 hF1_mc hL1 hnotSub hmod
    have hu21 : S₂ ∪ S₁ = Finset.univ := by rw [Finset.union_comm]; exact hu12
    have hi21 : S₂ ∩ S₁ = ∅ := by rw [Finset.inter_comm]; exact hi12
    have hl1 := (mem_starLines_iff M).mp hL1
    have hlt_i : M.rk (F₁ ∩ L₁) < 2 := by
      have hne_i : F₁ ∩ L₁ ≠ L₁ := fun h => hnotSub (h ▸ Finset.inter_subset_left)
      have hlt := M.rk_lt_of_ssubset (M.isFlat_inter hF1 hl1.1)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne_i⟩)
      omega
    have hle_u : M.rk (F₁ ∪ L₁) ≤ 5 := hr ▸ M.rk_mono (Finset.subset_univ _)
    have hcases : (M.rk (F₁ ∪ L₁) = 5 ∧ M.rk (F₁ ∩ L₁) = 0) ∨
        (M.rk (F₁ ∪ L₁) = 4 ∧ M.rk (F₁ ∩ L₁) = 1) := by omega
    rcases hcases with ⟨rU, rI⟩ | ⟨rU, rI⟩
    · -- `(5, 0)` impossible: `F₁ ∪ L₁` always lies inside a rank-4 flat!
      rcases hF1_mc with h1 | h2 | ⟨L₁', hL1', hsub1'⟩ | ⟨L₂, hL2, hsub2⟩
      · exact hnotSub (hl1.2.1.trans h1)
      · have hEq : F₁ = S₂ := (M.eq_of_subset_of_rk_eq hS2 h2 (by omega)).symm
        rw [hEq, Finset.union_comm] at rU; omega
      · by_cases hF1_S1 : F₁ = S₁
        · exact hnotSub (hF1_S1.symm ▸ hl1.2.1)
        · obtain ⟨hP1, hP2_rk, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hF1 hrF1 hL1' hsub1' hF1_S1
          have hsub_u : F₁ ∪ L₁ ⊆ S₁ ∪ (F₁ ∩ S₂) := by
            intro z hz
            rcases Finset.mem_union.mp hz with hzF | hzL
            · rcases Finset.mem_union.mp (hu12 ▸ Finset.mem_univ z) with hz1 | hz2
              · exact Finset.mem_union_left _ hz1
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzF, hz2⟩)
            · exact Finset.mem_union_left _ (hl1.2.1 hzL)
          have hle2 : M.rk (F₁ ∩ S₂) ≤ 2 := by
            by_contra hgt
            have hge3 : M.rk (F₁ ∩ S₂) = 3 := by
              have := hr2 ▸ M.rk_mono (Finset.inter_subset_right : F₁ ∩ S₂ ⊆ S₂); omega
            have hEq : F₁ = S₂ := M.eq_of_subset_of_rk_eq (M.isFlat_inter hF1 hS2)
              Finset.inter_subset_left (by omega) |>.symm.trans
              (M.eq_of_subset_of_rk_eq (M.isFlat_inter hF1 hS2) Finset.inter_subset_right (by omega))
            have hL1'_sub : L₁' ⊆ S₁ ∩ S₂ := Finset.subset_inter ((mem_starLines_iff M).mp hL1').2.1 (hEq ▸ hsub1')
            rw [hi12, Finset.subset_empty] at hL1'_sub
            have := ((mem_starLines_iff M).mp hL1').2.2.1; rw [hL1'_sub, M.rk_empty] at this; omega
          have hrk_ub : M.rk (S₁ ∪ (F₁ ∩ S₂)) ≤ 4 := by
            by_cases hr2F : M.rk (F₁ ∩ S₂) = 2
            · have hmem2 := hP2_rk hr2F
              rw [Finset.union_comm]; exact le_of_eq ((mem_starLines_iff M).mp hmem2).2.2.2
            · have hsubm := M.rk_submod S₁ (F₁ ∩ S₂); omega
          have := M.rk_mono hsub_u; omega
      · by_cases hF1_S2 : F₁ = S₂
        · rw [hF1_S2, Finset.union_comm] at rU; omega
        · obtain ⟨hP2, _, _⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hF1 hrF1 hL2 hsub2 hF1_S2
          have hsub_u : F₁ ∪ L₁ ⊆ L₂ ∪ S₁ := by
            intro z hz
            rcases Finset.mem_union.mp hz with hzF | hzL
            · rcases Finset.mem_union.mp (hu12 ▸ Finset.mem_univ z) with hz1 | hz2
              · exact Finset.mem_union_right _ hz1
              · exact Finset.mem_union_left _ (hP2 ▸ Finset.mem_inter.mpr ⟨hzF, hz2⟩)
            · exact Finset.mem_union_right _ (hl1.2.1 hzL)
          have := M.rk_mono hsub_u
          have hl2 := (mem_starLines_iff M).mp hL2
          omega
    · -- `(4, 1)` impossible: `F₁ ∩ L₁ = {x}` forces `L₁ ⊆ F₁`!
      obtain ⟨x, hx⟩ := (simple_rk_eq_one_iff M hS (M.isFlat_inter hF1 hl1.1)).mp rI
      have hxin := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
      rcases hF1_mc with h1 | h2 | ⟨L₁', hL1', hsub1'⟩ | ⟨L₂, hL2, hsub2⟩
      · exact hnotSub (hl1.2.1.trans h1)
      · have hEq : F₁ = S₂ := (M.eq_of_subset_of_rk_eq hS2 h2 (by omega)).symm
        exact Finset.notMem_empty x (hi12 ▸ Finset.mem_inter.mpr ⟨hl1.2.1 hxin.2, hEq ▸ hxin.1⟩)
      · by_cases hF1_S1 : F₁ = S₁
        · exact hnotSub (hF1_S1.symm ▸ hl1.2.1)
        · obtain ⟨hP1, _, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hF1 hrF1 hL1' hsub1' hF1_S1
          have hxL1' : x ∈ L₁' := hP1 ▸ Finset.mem_inter.mpr ⟨hxin.1, hl1.2.1 hxin.2⟩
          by_cases heq : L₁ = L₁'
          · exact hnotSub (heq.symm ▸ hsub1')
          · exact Finset.notMem_empty x
              (starLines_disjoint M hr hS1 hS2 hr1 hr2 hu12 hi12 hL1 hL1' heq ▸ Finset.mem_inter.mpr ⟨hxin.2, hxL1'⟩)
      · by_cases hF1_S2 : F₁ = S₂
        · exact Finset.notMem_empty x (hi12 ▸ Finset.mem_inter.mpr ⟨hl1.2.1 hxin.2, hF1_S2 ▸ hxin.1⟩)
        · obtain ⟨_, _, hmeet⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hF1 hrF1 hL2 hsub2 hF1_S2
          exact hnotSub (hmeet L₁ hL1 ⟨x, Finset.mem_inter.mpr ⟨hxin.1, hxin.2⟩⟩).1
  -- Main modular-cut intersection closure `hMC_mod`.
  have hMC_mod : ∀ F₁ ∈ MC, ∀ F₂ ∈ MC,
      M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) → F₁ ∩ F₂ ∈ MC := by
    -- Helper proving the ordered case `M.rk F₂ ≤ M.rk F₁`.
    have hmod_ord : ∀ F₁ ∈ MC, ∀ F₂ ∈ MC, M.rk F₂ ≤ M.rk F₁ →
        M.rk F₁ + M.rk F₂ = M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) → F₁ ∩ F₂ ∈ MC := by
      intro F₁ hF₁ F₂ hF₂ hle_rk hmod
      by_cases h12 : F₁ ⊆ F₂
      · rwa [Finset.inter_eq_left.mpr h12]
      by_cases h21 : F₂ ⊆ F₁
      · rwa [Finset.inter_eq_right.mpr h21]
      have hf1 := (hmem_MC F₁).mp hF₁
      have hf2 := (hmem_MC F₂).mp hF₂
      have hr1_ge2 := hMC_rk2 F₁ hF₁
      have hr2_ge2 := hMC_rk2 F₂ hF₂
      have hr1_lt5 : M.rk F₁ < 5 := by
        by_contra hge
        have hEq : F₁ = Finset.univ := M.eq_of_subset_of_rk_eq hf1.1 (Finset.subset_univ F₁)
          (by change M.rk F₁ = M.rank; have hle : M.rk F₁ ≤ M.rank := M.rk_mono (Finset.subset_univ F₁); omega)
        exact h21 (hEq.symm ▸ Finset.subset_univ F₂)
      have hlt_i : M.rk (F₁ ∩ F₂) < M.rk F₂ := by
        have hne : F₁ ∩ F₂ ≠ F₂ := fun h => h21 (h ▸ Finset.inter_subset_left)
        exact M.rk_lt_of_ssubset (M.isFlat_inter hf1.1 hf2.1)
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩)
      have hle_u : M.rk (F₁ ∪ F₂) ≤ 5 := hr ▸ M.rk_mono (Finset.subset_univ _)
      have hF1_in_2 : M.rk F₁ = 2 ∨ M.rk F₁ = 3 ∨ M.rk F₁ = 4 := by omega
      have hF2_in_2 : M.rk F₂ = 2 ∨ M.rk F₂ = 3 ∨ M.rk F₂ = 4 := by omega
      -- Helper: if `F ∈ MC` and `M.rk F = 2`, then `F ∈ LAstar ∨ F ∈ LBstar`.
      have hrk2_star : ∀ F ∈ MC, M.rk F = 2 → F ∈ LAstar ∨ F ∈ LBstar := by
        intro F hF hrF
        rcases ((hmem_MC F).mp hF).2 with h | h | ⟨L, hL, hLF⟩ | ⟨L, hL, hLF⟩
        · have := M.rk_mono h; omega
        · have := M.rk_mono h; omega
        · have hl := (mem_starLines_iff M).mp hL
          exact Or.inl (M.eq_of_subset_of_rk_eq hl.1 hLF (by omega) ▸ hL)
        · have hl := (mem_starLines_iff M).mp hL
          exact Or.inr (M.eq_of_subset_of_rk_eq hl.1 hLF (by omega) ▸ hL)
      -- Exhaust all 6 rank pairs `(rk F₁, rk F₂)` with `2 ≤ rk F₂ ≤ rk F₁ ≤ 4`:
      rcases hF1_in_2 with r1 | r1 | r1 <;> rcases hF2_in_2 with r2 | r2 | r2
      · -- Rank `(2, 2)`: impossible since `rk(F₁ ∩ F₂) = 0` and `rk(F₁ ∪ F₂) = 3`!
        exfalso
        have h1s := hrk2_star F₁ hF₁ r1
        have h2s := hrk2_star F₂ hF₂ r2
        have hne12 : F₁ ≠ F₂ := fun h => h12 (h ▸ Finset.Subset.rfl)
        rcases h1s with h1A | h1B <;> rcases h2s with h2A | h2B
        · have hdisj := starLines_disjoint M hr hSA hSB hrA hrB hu hi h1A h2A hne12
          have hle3 : M.rk (F₁ ∪ F₂) ≤ 3 := hrA ▸ M.rk_mono
            (Finset.union_subset ((mem_starLines_iff M).mp h1A).2.1 ((mem_starLines_iff M).mp h2A).2.1)
          rw [hdisj, M.rk_empty] at hmod; omega
        · have hdisj : F₁ ∩ F₂ = ∅ := Finset.subset_empty.mp (hi ▸
            Finset.inter_subset_inter ((mem_starLines_iff M).mp h1A).2.1 ((mem_starLines_iff M).mp h2B).2.1)
          have hr3 := starLines_join_rk3 M hr hSA hSB hrA hrB hu hi h1A h2B
          rw [hdisj, M.rk_empty, hr3] at hmod; omega
        · have hdisj : F₁ ∩ F₂ = ∅ := Finset.subset_empty.mp (hi' ▸
            Finset.inter_subset_inter ((mem_starLines_iff M).mp h1B).2.1 ((mem_starLines_iff M).mp h2A).2.1)
          have hr3 := starLines_join_rk3 M hr hSB hSA hrB hrA hu' hi' h1B h2A
          rw [hdisj, M.rk_empty, hr3] at hmod; omega
        · have hdisj := starLines_disjoint M hr hSB hSA hrB hrA hu' hi' h1B h2B hne12
          have hle3 : M.rk (F₁ ∪ F₂) ≤ 3 := hrB ▸ M.rk_mono
            (Finset.union_subset ((mem_starLines_iff M).mp h1B).2.1 ((mem_starLines_iff M).mp h2B).2.1)
          rw [hdisj, M.rk_empty] at hmod; omega
      · omega
      · omega
      · -- Rank `(3, 2)`: impossible by `hno_32_aux`!
        exfalso
        rcases hrk2_star F₂ hF₂ r2 with h2A | h2B
        · exact hno_32_aux hSA hSB hrA hrB hu hi hf1.1 r1 hf1.2 h2A h21 hmod
        · exact hno_32_aux hSB hSA hrB hrA hu' hi' hf1.1 r1
            (by rcases hf1.2 with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl h))) h2B h21 hmod
      · -- Rank `(3, 3)`: either `(5, 1)` (impossible!) or `(4, 2)` (`L = F₁ ∩ F₂ ∈ MC`).
        have hcases : (M.rk (F₁ ∪ F₂) = 5 ∧ M.rk (F₁ ∩ F₂) = 1) ∨
            (M.rk (F₁ ∪ F₂) = 4 ∧ M.rk (F₁ ∩ F₂) = 2) := by omega
        rcases hcases with ⟨rU, rI⟩ | ⟨rU, rI⟩
        · -- `(5, 1)` impossible!
          exfalso
          obtain ⟨z, hz⟩ := (simple_rk_eq_one_iff M hS (M.isFlat_inter hf1.1 hf2.1)).mp rI
          have hzin := Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)
          -- Symmetric helper for `z ∈ S₁`:
          have hno_51 : ∀ {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
              (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
              (hu12 : S₁ ∪ S₂ = Finset.univ) (hi12 : S₁ ∩ S₂ = ∅),
              z ∈ S₁ →
              (S₁ ⊆ F₁ ∨ S₂ ⊆ F₁ ∨ (∃ L ∈ starLines M S₁ S₂, L ⊆ F₁) ∨ (∃ L ∈ starLines M S₂ S₁, L ⊆ F₁)) →
              (S₁ ⊆ F₂ ∨ S₂ ⊆ F₂ ∨ (∃ L ∈ starLines M S₁ S₂, L ⊆ F₂) ∨ (∃ L ∈ starLines M S₂ S₁, L ⊆ F₂)) →
              False := by
            intro S₁ S₂ hS1 hS2 hr1 hr2 hu12 hi12 hz1 hmc1 hmc2
            have hu21 : S₂ ∪ S₁ = Finset.univ := by rw [Finset.union_comm]; exact hu12
            have hi21 : S₂ ∩ S₁ = ∅ := by rw [Finset.inter_comm]; exact hi12
            have hznot2 : z ∉ S₂ := fun hz2 => Finset.notMem_empty z (hi12 ▸ Finset.mem_inter.mpr ⟨hz1, hz2⟩)
            have hneS2_1 : F₁ ≠ S₂ := fun h => hznot2 (h ▸ hzin.1)
            have hneS2_2 : F₂ ≠ S₂ := fun h => hznot2 (h ▸ hzin.2)
            -- Neither `F₁` nor `F₂` can be `S₁` (if `F₁ = S₁`, then `F₂` contains `L₂ ∈ ℒ₂*`, giving `rk(F₁ ∪ F₂) = 4`!).
            have hnot_S1 : ∀ {G₁ G₂ : Finset α}, M.IsFlat G₁ → M.IsFlat G₂ → M.rk G₁ = 3 → M.rk G₂ = 3 →
                G₁ ∩ G₂ = {z} → M.rk (G₁ ∪ G₂) = 5 → G₁ = S₁ →
                (S₁ ⊆ G₂ ∨ S₂ ⊆ G₂ ∨ (∃ L ∈ starLines M S₁ S₂, L ⊆ G₂) ∨ (∃ L ∈ starLines M S₂ S₁, L ⊆ G₂)) →
                False := by
              intro G₁ G₂ hG1 hG2 hrG1 hrG2 hGi hGu hG1S1 hG2mc
              have hG2_ne_S1 : G₂ ≠ S₁ := fun h => by
                rw [hG1S1, h, Finset.inter_self] at hGi; rw [hGi, simple_rk_singleton M hS z] at hr1; omega
              have hG2_ne_S2 : G₂ ≠ S₂ := fun h => hznot2 (h ▸ (Finset.mem_inter.mp (hGi ▸ Finset.mem_singleton_self z)).2)
              rcases hG2mc with h | h | ⟨L₁, hL1, hsub1⟩ | ⟨L₂, hL2, hsub2⟩
              · exact hG2_ne_S1 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm
              · exact hG2_ne_S2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm
              · have hL1_sub : L₁ ⊆ {z} := hGi ▸ Finset.subset_inter (hG1S1.symm ▸ ((mem_starLines_iff M).mp hL1).2.1) hsub1
                have := M.rk_mono hL1_sub; rw [simple_rk_singleton M hS z, ((mem_starLines_iff M).mp hL1).2.2.1] at this; omega
              · obtain ⟨hP2, _, _⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hG2 hrG2 hL2 hsub2 hG2_ne_S2
                have hsubU : G₁ ∪ G₂ ⊆ L₂ ∪ S₁ := by
                  intro w hw
                  rcases Finset.mem_union.mp hw with hw1 | hw2
                  · exact Finset.mem_union_right _ (hG1S1 ▸ hw1)
                  · rcases Finset.mem_union.mp (hu12 ▸ Finset.mem_univ w) with h1 | h2
                    · exact Finset.mem_union_right _ h1
                    · exact Finset.mem_union_left _ (hP2 ▸ Finset.mem_inter.mpr ⟨hw2, h2⟩)
                have := M.rk_mono hsubU; have hl2 := (mem_starLines_iff M).mp hL2; omega
            have hneS1_1 : F₁ ≠ S₁ := fun h => hnot_S1 hf1.1 hf2.1 r1 r2 hz rU h hmc2
            have hneS1_2 : F₂ ≠ S₁ := fun h => hnot_S1 hf2.1 hf1.1 r2 r1 (Finset.inter_comm F₂ F₁ ▸ hz)
              (Finset.union_comm F₂ F₁ ▸ rU) h hmc1
            -- Also neither `F₁` nor `F₂` can contain `L₁ ∈ starLines M S₁ S₂`!
            have hnot_L1 : ∀ {G₁ G₂ : Finset α}, M.IsFlat G₁ → M.IsFlat G₂ → M.rk G₁ = 3 → M.rk G₂ = 3 →
                G₁ ∩ G₂ = {z} → G₁ ≠ S₁ → G₂ ≠ S₁ → G₂ ≠ S₂ →
                (∃ L₁ ∈ starLines M S₁ S₂, L₁ ⊆ G₁) →
                (S₁ ⊆ G₂ ∨ S₂ ⊆ G₂ ∨ (∃ L ∈ starLines M S₁ S₂, L ⊆ G₂) ∨ (∃ L ∈ starLines M S₂ S₁, L ⊆ G₂)) →
                False := by
              intro G₁ G₂ hG1 hG2 hrG1 hrG2 hGi h1n h2n1 h2n2 ⟨L₁, hL1, hsub1⟩ hG2mc
              obtain ⟨hP1, _, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hG1 hrG1 hL1 hsub1 h1n
              have hzG1 : z ∈ G₁ := (Finset.mem_inter.mp (hGi ▸ Finset.mem_singleton_self z)).1
              have hzG2 : z ∈ G₂ := (Finset.mem_inter.mp (hGi ▸ Finset.mem_singleton_self z)).2
              have hzL1 : z ∈ L₁ := hP1 ▸ Finset.mem_inter.mpr ⟨hzG1, hz1⟩
              rcases hG2mc with h | h | ⟨L₁', hL1', hsub1'⟩ | ⟨L₂, hL2, hsub2⟩
              · exact h2n1 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm
              · exact h2n2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm
              · obtain ⟨hP1', _, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hG2 hrG2 hL1' hsub1' h2n1
                have hzL1' : z ∈ L₁' := hP1' ▸ Finset.mem_inter.mpr ⟨hzG2, hz1⟩
                have hLeq : L₁ = L₁' := by
                  by_contra hne
                  exact Finset.notMem_empty z
                    (starLines_disjoint M hr hS1 hS2 hr1 hr2 hu12 hi12 hL1 hL1' hne ▸ Finset.mem_inter.mpr ⟨hzL1, hzL1'⟩)
                have hL1_sub : L₁ ⊆ {z} := hGi ▸ Finset.subset_inter hsub1 (hLeq ▸ hsub1')
                have := M.rk_mono hL1_sub; rw [simple_rk_singleton M hS z, ((mem_starLines_iff M).mp hL1).2.2.1] at this; omega
              · obtain ⟨_, _, hmeet⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hG2 hrG2 hL2 hsub2 h2n2
                have hL1_in2 := (hmeet L₁ hL1 ⟨z, Finset.mem_inter.mpr ⟨hzG2, hzL1⟩⟩).1
                have hL1_sub : L₁ ⊆ {z} := hGi ▸ Finset.subset_inter hsub1 hL1_in2
                have := M.rk_mono hL1_sub; rw [simple_rk_singleton M hS z, ((mem_starLines_iff M).mp hL1).2.2.1] at this; omega
            -- Hence BOTH `F₁` and `F₂` contain lines of `starLines M S₂ S₁`, so `F₁ ∪ F₂ ⊆ cl (insert z S₂)` (rk 4)!
            have h1_L2 : ∃ L₂ ∈ starLines M S₂ S₁, L₂ ⊆ F₁ := by
              rcases hmc1 with h | h | hL | hL
              · exact (hneS1_1 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm).elim
              · exact (hneS2_1 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm).elim
              · exact (hnot_L1 hf1.1 hf2.1 r1 r2 hz hneS1_1 hneS1_2 hneS2_2 hL hmc2).elim
              · exact hL
            have h2_L2 : ∃ L₂ ∈ starLines M S₂ S₁, L₂ ⊆ F₂ := by
              rcases hmc2 with h | h | hL | hL
              · exact (hneS1_2 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm).elim
              · exact (hneS2_2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm).elim
              · exact (hnot_L1 hf2.1 hf1.1 r2 r1 (Finset.inter_comm F₂ F₁ ▸ hz) hneS1_2 hneS1_1 hneS2_1 hL hmc1).elim
              · exact hL
            obtain ⟨L2a, hL2a, hsub2a⟩ := h1_L2
            obtain ⟨L2b, hL2b, hsub2b⟩ := h2_L2
            have hznotL2a : z ∉ L2a := fun h => hznot2 (((mem_starLines_iff M).mp hL2a).2.1 h)
            have hznotL2b : z ∉ L2b := fun h => hznot2 (((mem_starLines_iff M).mp hL2b).2.1 h)
            have hF1_eq : F₁ = M.cl (insert z L2a) := (M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
              (M.cl_subset_of_isFlat hf1.1 (Finset.insert_subset hzin.1 hsub2a))
              (by rw [rk_cl_insert_eq_succ M ((mem_starLines_iff M).mp hL2a).1 hznotL2a,
                ((mem_starLines_iff M).mp hL2a).2.2.1, r1])).symm
            have hF2_eq : F₂ = M.cl (insert z L2b) := (M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
              (M.cl_subset_of_isFlat hf2.1 (Finset.insert_subset hzin.2 hsub2b))
              (by rw [rk_cl_insert_eq_succ M ((mem_starLines_iff M).mp hL2b).1 hznotL2b,
                ((mem_starLines_iff M).mp hL2b).2.2.1, r2])).symm
            have hsubU : F₁ ∪ F₂ ⊆ M.cl (insert z S₂) := Finset.union_subset
              (hF1_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
                (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self z S₂))
                  (((mem_starLines_iff M).mp hL2a).2.1.trans ((Finset.subset_insert z S₂).trans (M.subset_cl _)))))
              (hF2_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _)
                (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self z S₂))
                  (((mem_starLines_iff M).mp hL2b).2.1.trans ((Finset.subset_insert z S₂).trans (M.subset_cl _)))))
            have hle4 := M.rk_mono hsubU
            rw [rk_cl_insert_eq_succ M hS2 hznot2, hr2] at hle4
            omega
          rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ z) with hzA | hzB
          · exact hno_51 hSA hSB hrA hrB hu hi hzA hf1.2 hf2.2
          · exact hno_51 hSB hSA hrB hrA hu' hi' hzB
              (by rcases hf1.2 with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h)))
              (by rcases hf2.2 with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h)))
        · -- `(4, 2)`: let `L = F₁ ∩ F₂` (`rk L = 2`, `rk(F₁ ∪ F₂) = 4`).
          set L := F₁ ∩ F₂
          have hLf : M.IsFlat L := M.isFlat_inter hf1.1 hf2.1
          -- Symmetric helper when `L ⊆ S₁`:
          have hL_in_S : ∀ {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
              (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
              (hu12 : S₁ ∪ S₂ = Finset.univ) (hi12 : S₁ ∩ S₂ = ∅),
              L ⊆ S₁ →
              (S₁ ⊆ F₁ ∨ S₂ ⊆ F₁ ∨ (∃ K ∈ starLines M S₁ S₂, K ⊆ F₁) ∨ (∃ K ∈ starLines M S₂ S₁, K ⊆ F₁)) →
              (S₁ ⊆ F₂ ∨ S₂ ⊆ F₂ ∨ (∃ K ∈ starLines M S₁ S₂, K ⊆ F₂) ∨ (∃ K ∈ starLines M S₂ S₁, K ⊆ F₂)) →
              L ∈ starLines M S₁ S₂ := by
            intro S₁ S₂ hS1 hS2 hr1 hr2 hu12 hi12 hLS1 hmc1 hmc2
            have hu21 : S₂ ∪ S₁ = Finset.univ := by rw [Finset.union_comm]; exact hu12
            have hi21 : S₂ ∩ S₁ = ∅ := by rw [Finset.inter_comm]; exact hi12
            -- Notice `F₁ ≠ S₂` and `F₂ ≠ S₂` (since `L ⊆ S₁` and `L` nonempty).
            have hLne : L.Nonempty := by
              by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at rI; omega
            obtain ⟨x0, hx0⟩ := hLne
            have hx0not2 : x0 ∉ S₂ := fun hx2 => Finset.notMem_empty x0 (hi12 ▸ Finset.mem_inter.mpr ⟨hLS1 hx0, hx2⟩)
            have h1_ne_S2 : F₁ ≠ S₂ := fun h => hx0not2 (h ▸ (Finset.mem_inter.mp hx0).1)
            have h2_ne_S2 : F₂ ≠ S₂ := fun h => hx0not2 (h ▸ (Finset.mem_inter.mp hx0).2)
            -- If `F₁ ≠ S₁` and `∃ K ∈ ℒ₁*, K ⊆ F₁`, then `K = F₁ ∩ S₁ = L`!
            by_cases h1K : F₁ ≠ S₁ ∧ ∃ K ∈ starLines M S₁ S₂, K ⊆ F₁
            · obtain ⟨h1ne, K, hK, hKF1⟩ := h1K
              obtain ⟨hP1, _, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hf1.1 r1 hK hKF1 h1ne
              have hLK : L ⊆ K := hP1 ▸ Finset.subset_inter Finset.inter_subset_left hLS1
              exact M.eq_of_subset_of_rk_eq hLf hLK (by rw [rI, ((mem_starLines_iff M).mp hK).2.2.1]) ▸ hK
            by_cases h2K : F₂ ≠ S₁ ∧ ∃ K ∈ starLines M S₁ S₂, K ⊆ F₂
            · obtain ⟨h2ne, K, hK, hKF2⟩ := h2K
              obtain ⟨hP1, _, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hf2.1 r2 hK hKF2 h2ne
              have hLK : L ⊆ K := hP1 ▸ Finset.subset_inter Finset.inter_subset_right hLS1
              exact M.eq_of_subset_of_rk_eq hLf hLK (by rw [rI, ((mem_starLines_iff M).mp hK).2.2.1]) ▸ hK
            -- Otherwise each `F_i` is either `S₁` or contains some `L₂ ∈ starLines M S₂ S₁`.
            -- Not both can be `S₁` (since `¬ F₁ ⊆ F₂`).
            by_cases h1S1 : F₁ = S₁
            · have h2L2 : ∃ K ∈ starLines M S₂ S₁, K ⊆ F₂ := by
                rcases hmc2 with h | h | hK | hK
                · exact (h12 (h1S1.symm ▸ h)).elim
                · exact (h2_ne_S2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm).elim
                · exact (h2K ⟨fun h => h12 (h1S1.symm ▸ h.symm ▸ Finset.Subset.rfl), hK⟩).elim
                · exact hK
              obtain ⟨K, hK, hKF2⟩ := h2L2
              obtain ⟨_, hP2_rk, _⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hf2.1 r2 hK hKF2 h2_ne_S2
              have hEq : F₂ ∩ S₁ = L := by rw [← h1S1, Finset.inter_comm]
              rw [← hEq]; exact hP2_rk (by rw [hEq]; exact rI)
            by_cases h2S1 : F₂ = S₁
            · have h1L2 : ∃ K ∈ starLines M S₂ S₁, K ⊆ F₁ := by
                rcases hmc1 with h | h | hK | hK
                · exact (h21 (h2S1.symm ▸ h)).elim
                · exact (h1_ne_S2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm).elim
                · exact (h1K ⟨h1S1, hK⟩).elim
                · exact hK
              obtain ⟨K, hK, hKF1⟩ := h1L2
              obtain ⟨_, hP2_rk, _⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hf1.1 r1 hK hKF1 h1_ne_S2
              have hEq : F₁ ∩ S₁ = L := by rw [← h2S1]
              rw [← hEq]; exact hP2_rk (by rw [hEq]; exact rI)
            -- Both `F₁` and `F₂` contain lines `K₁, K₂ ∈ starLines M S₂ S₁` (distinct, else `F₁ = cl(K₁ ∪ L) = F₂`!).
            have h1L2 : ∃ K ∈ starLines M S₂ S₁, K ⊆ F₁ := by
              rcases hmc1 with h | h | hK | hK
              · exact (h1S1 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm).elim
              · exact (h1_ne_S2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm).elim
              · exact (h1K ⟨h1S1, hK⟩).elim
              · exact hK
            have h2L2 : ∃ K ∈ starLines M S₂ S₁, K ⊆ F₂ := by
              rcases hmc2 with h | h | hK | hK
              · exact (h2S1 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm).elim
              · exact (h2_ne_S2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm).elim
              · exact (h2K ⟨h2S1, hK⟩).elim
              · exact hK
            obtain ⟨K₁, hK1, hK1F1⟩ := h1L2
            obtain ⟨K₂, hK2, hK2F2⟩ := h2L2
            have hK12_ne : K₁ ≠ K₂ := by
              intro hEq
              have hK1_sub : K₁ ⊆ L := Finset.subset_inter hK1F1 (hEq ▸ hK2F2)
              have hxK1 : K₁.Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
                have := ((mem_starLines_iff M).mp hK1).2.2.1; rw [h, M.rk_empty] at this; omega
              obtain ⟨y, hy⟩ := hxK1
              exact Finset.notMem_empty y (hi12 ▸ Finset.mem_inter.mpr ⟨hLS1 (hK1_sub hy), ((mem_starLines_iff M).mp hK1).2.1 hy⟩)
            have hK12_rk : M.rk (K₁ ∪ K₂) = 3 := by
              have hk1 := (mem_starLines_iff M).mp hK1
              have hk2 := (mem_starLines_iff M).mp hK2
              have hss : K₁ ⊂ K₁ ∪ K₂ := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.subset_union_left, fun h => hK12_ne (M.eq_of_subset_of_rk_eq hk2.1
                  (h ▸ Finset.subset_union_right) (by omega)).symm⟩
              have hlt := M.rk_lt_of_ssubset hk1.1 hss
              have hle : M.rk (K₁ ∪ K₂) ≤ 3 := hr2 ▸ M.rk_mono (Finset.union_subset hk1.2.1 hk2.2.1)
              omega
            have hcl_S2 : M.cl (K₁ ∪ K₂) = S₂ := M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
              (M.cl_subset_of_isFlat hS2 (Finset.union_subset ((mem_starLines_iff M).mp hK1).2.1
                ((mem_starLines_iff M).mp hK2).2.1)) (by rw [M.rk_cl, hK12_rk, hr2])
            have hsub_H : L ∪ S₂ ⊆ M.cl (F₁ ∪ F₂) := Finset.union_subset
              (Finset.inter_subset_left.trans (Finset.subset_union_left.trans (M.subset_cl _)))
              (hcl_S2 ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) (Finset.union_subset
                (hK1F1.trans (Finset.subset_union_left.trans (M.subset_cl _)))
                (hK2F2.trans (Finset.subset_union_right.trans (M.subset_cl _)))))
            have hle4 : M.rk (L ∪ S₂) ≤ 4 := by
              have := M.rk_mono hsub_H; rwa [M.rk_cl, rU] at this
            have hge4 : 4 ≤ M.rk (L ∪ S₂) := by
              have hlt := hS2 x0 hx0not2
              have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S₂ hx0) Finset.subset_union_right)
              omega
            exact (mem_starLines_iff M).mpr ⟨hLf, hLS1, rI, by omega⟩
          -- Check whether `L ⊆ S_A`, `L ⊆ S_B`, or `L` meets both `S_A` and `S_B` (impossible!).
          by_cases hLA : L ⊆ S_A
          · exact (hmem_MC L).mpr ⟨hLf, Or.inr (Or.inr (Or.inl ⟨L, hL_in_S hSA hSB hrA hrB hu hi hLA hf1.2 hf2.2, Finset.Subset.rfl⟩))⟩
          by_cases hLB : L ⊆ S_B
          · exact (hmem_MC L).mpr ⟨hLf, Or.inr (Or.inr (Or.inr ⟨L, hL_in_S hSB hSA hrB hrA hu' hi' hLB
              (by rcases hf1.2 with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h)))
              (by rcases hf2.2 with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inr (Or.inr (Or.inl h))), Finset.Subset.rfl⟩))⟩
          · -- `L` meets both `S_A` (at `x`) and `S_B` (at `y`) -> contradiction!
            exfalso
            obtain ⟨y, hyL, hynotA⟩ := Finset.not_subset.mp hLA
            obtain ⟨x, hxL, hxnotB⟩ := Finset.not_subset.mp hLB
            have hyB : y ∈ S_B := by
              rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ y) with h | h
              · exact (hynotA h).elim
              · exact h
            have hxA : x ∈ S_A := by
              rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h | h
              · exact h
              · exact (hxnotB h).elim
            have h1_neA : F₁ ≠ S_A := fun h => hynotA (h ▸ (Finset.mem_inter.mp hyL).1)
            have h1_neB : F₁ ≠ S_B := fun h => hxnotB (h ▸ (Finset.mem_inter.mp hxL).1)
            have h2_neA : F₂ ≠ S_A := fun h => hynotA (h ▸ (Finset.mem_inter.mp hyL).2)
            have h2_neB : F₂ ≠ S_B := fun h => hxnotB (h ▸ (Finset.mem_inter.mp hxL).2)
            have hcontra_cross : ∀ {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
                (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
                (hu12 : S₁ ∪ S₂ = Finset.univ) (hi12 : S₁ ∩ S₂ = ∅)
                {a b : α}, a ∈ L → b ∈ L → a ∈ S₁ → b ∈ S₂ →
                F₁ ≠ S₁ → F₁ ≠ S₂ → F₂ ≠ S₁ → F₂ ≠ S₂ →
                (∃ K₁ ∈ starLines M S₁ S₂, K₁ ⊆ F₁) →
                (S₁ ⊆ F₂ ∨ S₂ ⊆ F₂ ∨ (∃ K ∈ starLines M S₁ S₂, K ⊆ F₂) ∨ (∃ K ∈ starLines M S₂ S₁, K ⊆ F₂)) →
                False := by
              intro S₁ S₂ hS1 hS2 hr1 hr2 hu12 hi12 a b haL hbL ha1 hb2 h1n1 h1n2 h2n1 h2n2 ⟨K₁, hK1, hK1F1⟩ hmc2
              have hu21 : S₂ ∪ S₁ = Finset.univ := by rw [Finset.union_comm]; exact hu12
              have hi21 : S₂ ∩ S₁ = ∅ := by rw [Finset.inter_comm]; exact hi12
              obtain ⟨hP1, _, hmeet1⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hf1.1 r1 hK1 hK1F1 h1n1
              have haK1 : a ∈ K₁ := hP1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haL).1, ha1⟩
              have hbnotK1 : b ∉ K₁ := fun h => Finset.notMem_empty b
                (hi12 ▸ Finset.mem_inter.mpr ⟨((mem_starLines_iff M).mp hK1).2.1 h, hb2⟩)
              have hF1_eq : F₁ = M.cl (insert b K₁) := (M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
                (M.cl_subset_of_isFlat hf1.1 (Finset.insert_subset (Finset.mem_inter.mp hbL).1 hK1F1))
                (by rw [rk_cl_insert_eq_succ M ((mem_starLines_iff M).mp hK1).1 hbnotK1,
                  ((mem_starLines_iff M).mp hK1).2.2.1, r1])).symm
              rcases hmc2 with h | h | ⟨K₁', hK1', hK1'F2⟩ | ⟨K₂, hK2, hK2F2⟩
              · exact h2n1 (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm
              · exact h2n2 (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm
              · obtain ⟨hP1', _, _⟩ := plane_above_starLine M hr hS1 hS2 hr1 hr2 hu12 hi12 hf2.1 r2 hK1' hK1'F2 h2n1
                have haK1' : a ∈ K₁' := hP1' ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haL).2, ha1⟩
                have hKeq : K₁ = K₁' := by
                  by_contra hne
                  exact Finset.notMem_empty a
                    (starLines_disjoint M hr hS1 hS2 hr1 hr2 hu12 hi12 hK1 hK1' hne ▸ Finset.mem_inter.mpr ⟨haK1, haK1'⟩)
                have hF1_sub : F₁ ⊆ F₂ := hF1_eq ▸ M.cl_subset_of_isFlat hf2.1
                  (Finset.insert_subset (Finset.mem_inter.mp hbL).2 (hKeq ▸ hK1'F2))
                exact h12 hF1_sub
              · obtain ⟨hP2, _, hmeet2⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hf2.1 r2 hK2 hK2F2 h2n2
                have hbK2 : b ∈ K₂ := hP2 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbL).2, hb2⟩
                have hEq1 := (hmeet1 K₂ hK2 ⟨b, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbL).1, hbK2⟩⟩).2
                have hEq2 := (hmeet2 K₁ hK1 ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haL).2, haK1⟩⟩).2
                rw [Finset.union_comm] at hEq2
                exact h12 (hEq1.trans hEq2.symm ▸ Finset.Subset.rfl)
            rcases hf1.2 with h | h | hK | hK
            · exact h1_neA (M.eq_of_subset_of_rk_eq hSA h (by omega)).symm
            · exact h1_neB (M.eq_of_subset_of_rk_eq hSB h (by omega)).symm
            · exact hcontra_cross hSA hSB hrA hrB hu hi hxL hyL hxA hyB h1_neA h1_neB h2_neA h2_neB hK hf2.2
            · exact hcontra_cross hSB hSA hrB hrA hu' hi' hyL hxL hyB hxA h1_neB h1_neA h2_neB h2_neA hK
                (by rcases hf2.2 with h | h | h | h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inl h
                    · exact Or.inr (Or.inr (Or.inr h))
                    · exact Or.inr (Or.inr (Or.inl h)))
      · omega
      · -- Rank `(4, 2)`: impossible by (c) + (d)!
        exfalso
        have hrI1 : M.rk (F₁ ∩ F₂) = 1 := by omega
        obtain ⟨x, hx⟩ := (simple_rk_eq_one_iff M hS (M.isFlat_inter hf1.1 hf2.1)).mp hrI1
        have hxin := Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)
        rcases hMC_hyp_d F₁ hF₁ r1 with h1A | h1B <;> rcases hrk2_star F₂ hF₂ r2 with h2A | h2B
        · exact h21 (((mem_starLines_iff M).mp h2A).2.1.trans h1A)
        · exact h21 (hyp_absorb_starLine M hSA hrA hi hf1.1 r1 h1A h2B ⟨x, Finset.mem_inter.mpr hxin⟩)
        · exact h21 (hyp_absorb_starLine M hSB hrB hi' hf1.1 r1 h1B h2A ⟨x, Finset.mem_inter.mpr hxin⟩)
        · exact h21 (((mem_starLines_iff M).mp h2B).2.1.trans h1B)
      · -- Rank `(4, 3)`: `rk(F₁ ∩ F₂) = 2`; by (d) WLOG `S₁ ⊆ F₁`.
        have hrI2 : M.rk (F₁ ∩ F₂) = 2 := by omega
        have h43_aux : ∀ {S₁ S₂ : Finset α} (hS1 : M.IsFlat S₁) (hS2 : M.IsFlat S₂)
            (hr1 : M.rk S₁ = 3) (hr2 : M.rk S₂ = 3)
            (hu12 : S₁ ∪ S₂ = Finset.univ) (hi12 : S₁ ∩ S₂ = ∅),
            S₁ ⊆ F₁ →
            (S₁ ⊆ F₂ ∨ S₂ ⊆ F₂ ∨ (∃ K ∈ starLines M S₁ S₂, K ⊆ F₂) ∨ (∃ K ∈ starLines M S₂ S₁, K ⊆ F₂)) →
            (F₁ ∩ F₂ ∈ starLines M S₁ S₂ ∨ F₁ ∩ F₂ ∈ starLines M S₂ S₁) := by
          intro S₁ S₂ hS1 hS2 hr1 hr2 hu12 hi12 hS1F1 hmc2
          have hu21 : S₂ ∪ S₁ = Finset.univ := by rw [Finset.union_comm]; exact hu12
          have hi21 : S₂ ∩ S₁ = ∅ := by rw [Finset.inter_comm]; exact hi12
          set L := F₁ ∩ F₂
          have hLf : M.IsFlat L := M.isFlat_inter hf1.1 hf2.1
          rcases hmc2 with h | h | ⟨K, hK, hKF2⟩ | ⟨K, hK, hKF2⟩
          · exfalso
            have hEq : F₂ = S₁ := (M.eq_of_subset_of_rk_eq hS1 h (by omega)).symm
            exact h21 (hEq.symm ▸ hS1F1)
          · right
            have hEq : F₂ = S₂ := (M.eq_of_subset_of_rk_eq hS2 h (by omega)).symm
            have hLS2 : L ⊆ S₂ := hEq ▸ Finset.inter_subset_right
            have hsubF1 : L ∪ S₁ ⊆ F₁ := Finset.union_subset Finset.inter_subset_left hS1F1
            have hle4 : M.rk (L ∪ S₁) ≤ 4 := r1 ▸ M.rk_mono hsubF1
            have hLne : L.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, M.rk_empty] at hrI2; omega
            obtain ⟨y, hyL⟩ := hLne
            have hynot1 : y ∉ S₁ := fun hy1 => Finset.notMem_empty y (hi12 ▸ Finset.mem_inter.mpr ⟨hy1, hLS2 hyL⟩)
            have hge4 : 4 ≤ M.rk (L ∪ S₁) := by
              have hlt := hS1 y hynot1
              have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S₁ hyL) Finset.subset_union_right)
              omega
            exact (mem_starLines_iff M).mpr ⟨hLf, hLS2, hrI2, by omega⟩
          · left
            have hKL : K ⊆ L := Finset.subset_inter (((mem_starLines_iff M).mp hK).2.1.trans hS1F1) hKF2
            exact M.eq_of_subset_of_rk_eq ((mem_starLines_iff M).mp hK).1 hKL
              (by rw [((mem_starLines_iff M).mp hK).2.2.1, hrI2]) ▸ hK
          · by_cases hF2S2 : F₂ = S₂
            · right
              have hLS2 : L ⊆ S₂ := hF2S2 ▸ Finset.inter_subset_right
              have hsubF1 : L ∪ S₁ ⊆ F₁ := Finset.union_subset Finset.inter_subset_left hS1F1
              have hle4 : M.rk (L ∪ S₁) ≤ 4 := r1 ▸ M.rk_mono hsubF1
              have hLne : L.Nonempty := by
                by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, M.rk_empty] at hrI2; omega
              obtain ⟨y, hyL⟩ := hLne
              have hynot1 : y ∉ S₁ := fun hy1 => Finset.notMem_empty y (hi12 ▸ Finset.mem_inter.mpr ⟨hy1, hLS2 hyL⟩)
              have hge4 : 4 ≤ M.rk (L ∪ S₁) := by
                have hlt := hS1 y hynot1
                have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S₁ hyL) Finset.subset_union_right)
                omega
              exact (mem_starLines_iff M).mpr ⟨hLf, hLS2, hrI2, by omega⟩
            · by_cases hmeet : (F₁ ∩ K).Nonempty
              · right
                have hKF1 := hyp_absorb_starLine M hS1 hr1 hi12 hf1.1 r1 hS1F1 hK hmeet
                have hKL : K ⊆ L := Finset.subset_inter hKF1 hKF2
                exact M.eq_of_subset_of_rk_eq ((mem_starLines_iff M).mp hK).1 hKL
                  (by rw [((mem_starLines_iff M).mp hK).2.2.1, hrI2]) ▸ hK
              · left
                obtain ⟨hP2, hP2_rk, _⟩ := plane_above_starLine M hr hS2 hS1 hr2 hr1 hu21 hi21 hf2.1 r2 hK hKF2 hF2S2
                have hLsub : L ⊆ F₂ ∩ S₁ := by
                  intro x hxL
                  have hx1 := (Finset.mem_inter.mp hxL).1
                  have hx2 := (Finset.mem_inter.mp hxL).2
                  rcases Finset.mem_union.mp (hu12 ▸ Finset.mem_univ x) with h1 | h2
                  · exact Finset.mem_inter.mpr ⟨hx2, h1⟩
                  · exfalso
                    have hxK : x ∈ K := hP2 ▸ Finset.mem_inter.mpr ⟨hx2, h2⟩
                    exact hmeet ⟨x, Finset.mem_inter.mpr ⟨hx1, hxK⟩⟩
                have hle2 : M.rk (F₂ ∩ S₁) ≤ 2 := by
                  by_contra hgt
                  have hge3 : M.rk (F₂ ∩ S₁) = 3 := by
                    have := hr1 ▸ M.rk_mono (Finset.inter_subset_right : F₂ ∩ S₁ ⊆ S₁); omega
                  have hS1F2 : S₁ ⊆ F₂ := (M.eq_of_subset_of_rk_eq (M.isFlat_inter hf2.1 hS1)
                    Finset.inter_subset_right (by omega)) ▸ Finset.inter_subset_left
                  exact h21 ((M.eq_of_subset_of_rk_eq hS1 hS1F2 (by omega)).symm ▸ hS1F1)
                have hge2 := M.rk_mono hLsub
                have hr2_eq : M.rk (F₂ ∩ S₁) = 2 := by omega
                have hLeq : L = F₂ ∩ S₁ := M.eq_of_subset_of_rk_eq hLf hLsub (by omega)
                rw [hLeq]; exact hP2_rk hr2_eq
        rcases hMC_hyp_d F₁ hF₁ r1 with h1A | h1B
        · rcases h43_aux hSA hSB hrA hrB hu hi h1A hf2.2 with hA | hB
          · exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inr (Or.inl ⟨_, hA, Finset.Subset.rfl⟩))⟩
          · exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inr (Or.inr ⟨_, hB, Finset.Subset.rfl⟩))⟩
        · rcases h43_aux hSB hSA hrB hrA hu' hi' h1B
            (by rcases hf2.2 with h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl h))) with hB | hA
          · exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inr (Or.inr ⟨_, hB, Finset.Subset.rfl⟩))⟩
          · exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inr (Or.inl ⟨_, hA, Finset.Subset.rfl⟩))⟩
      · -- Rank `(4, 4)`: `rk(F₁ ∩ F₂) = 3`; by (d) each contains `S_A` or `S_B`.
        have hrI3 : M.rk (F₁ ∩ F₂) = 3 := by omega
        rcases hMC_hyp_d F₁ hF₁ r1 with h1A | h1B <;> rcases hMC_hyp_d F₂ hF₂ r2 with h2A | h2B
        · exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inl (Finset.subset_inter h1A h2A)⟩
        · -- `S_A ⊆ F₁` and `S_B ⊆ F₂`: at least one of `F₂ ∩ S_A` or `F₁ ∩ S_B` has rank `≥ 2`!
          have hI_eq : F₁ ∩ F₂ = (F₂ ∩ S_A) ∪ (F₁ ∩ S_B) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hx1, hx2⟩
              rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with hA | hB
              · exact Or.inl ⟨hx2, hA⟩
              · exact Or.inr ⟨hx1, hB⟩
            · rintro (⟨hx2, hA⟩ | ⟨hx1, hB⟩)
              · exact ⟨h1A hA, hx2⟩
              · exact ⟨hx1, h2B hB⟩
          have hsubm := M.rk_submod (F₂ ∩ S_A) (F₁ ∩ S_B)
          rw [← hI_eq] at hsubm
          have h2_ge : 2 ≤ M.rk (F₂ ∩ S_A) ∨ 2 ≤ M.rk (F₁ ∩ S_B) := by omega
          rcases h2_ge with hgeA | hgeB
          · by_cases h3A : M.rk (F₂ ∩ S_A) = 3
            · have hSAF2 : S_A ⊆ F₂ := (M.eq_of_subset_of_rk_eq (M.isFlat_inter hf2.1 hSA)
                Finset.inter_subset_right (by omega)) ▸ Finset.inter_subset_left
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inl (Finset.subset_inter h1A hSAF2)⟩
            · have hleA : M.rk (F₂ ∩ S_A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
              have hr2A : M.rk (F₂ ∩ S_A) = 2 := by omega
              have hneA : (F₂ ∩ S_A).Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hr2A; omega
              obtain ⟨x, hx⟩ := hneA
              have hxnotB : x ∉ S_B := fun hxB => Finset.notMem_empty x
                (hi ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hxB⟩)
              have hge4 : 4 ≤ M.rk ((F₂ ∩ S_A) ∪ S_B) := by
                have hlt := hSB x hxnotB
                have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S_B hx) Finset.subset_union_right)
                omega
              have hle4 : M.rk ((F₂ ∩ S_A) ∪ S_B) ≤ 4 := r2 ▸ M.rk_mono (Finset.union_subset Finset.inter_subset_left h2B)
              have hstar : F₂ ∩ S_A ∈ LAstar := (mem_starLines_iff M).mpr
                ⟨M.isFlat_inter hf2.1 hSA, Finset.inter_subset_right, hr2A, by omega⟩
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1,
                Or.inr (Or.inr (Or.inl ⟨F₂ ∩ S_A, hstar, hI_eq.symm ▸ Finset.subset_union_left⟩))⟩
          · by_cases h3B : M.rk (F₁ ∩ S_B) = 3
            · have hSBF1 : S_B ⊆ F₁ := (M.eq_of_subset_of_rk_eq (M.isFlat_inter hf1.1 hSB)
                Finset.inter_subset_right (by omega)) ▸ Finset.inter_subset_left
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inl (Finset.subset_inter hSBF1 h2B))⟩
            · have hleB : M.rk (F₁ ∩ S_B) ≤ 3 := hrB ▸ M.rk_mono Finset.inter_subset_right
              have hr2B : M.rk (F₁ ∩ S_B) = 2 := by omega
              have hneB : (F₁ ∩ S_B).Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hr2B; omega
              obtain ⟨y, hy⟩ := hneB
              have hynotA : y ∉ S_A := fun hyA => Finset.notMem_empty y
                (hi ▸ Finset.mem_inter.mpr ⟨hyA, (Finset.mem_inter.mp hy).2⟩)
              have hge4 : 4 ≤ M.rk ((F₁ ∩ S_B) ∪ S_A) := by
                have hlt := hSA y hynotA
                have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S_A hy) Finset.subset_union_right)
                omega
              have hle4 : M.rk ((F₁ ∩ S_B) ∪ S_A) ≤ 4 := r1 ▸ M.rk_mono (Finset.union_subset Finset.inter_subset_left h1A)
              have hstar : F₁ ∩ S_B ∈ LBstar := (mem_starLines_iff M).mpr
                ⟨M.isFlat_inter hf1.1 hSB, Finset.inter_subset_right, hr2B, by omega⟩
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1,
                Or.inr (Or.inr (Or.inr ⟨F₁ ∩ S_B, hstar, hI_eq.symm ▸ Finset.subset_union_right⟩))⟩
        · -- `S_B ⊆ F₁` and `S_A ⊆ F₂`: symmetric!
          have hI_eq : F₁ ∩ F₂ = (F₁ ∩ S_A) ∪ (F₂ ∩ S_B) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hx1, hx2⟩
              rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with hA | hB
              · exact Or.inl ⟨hx1, hA⟩
              · exact Or.inr ⟨hx2, hB⟩
            · rintro (⟨hx1, hA⟩ | ⟨hx2, hB⟩)
              · exact ⟨hx1, h2A hA⟩
              · exact ⟨h1B hB, hx2⟩
          have hsubm := M.rk_submod (F₁ ∩ S_A) (F₂ ∩ S_B)
          rw [← hI_eq] at hsubm
          have h2_ge : 2 ≤ M.rk (F₁ ∩ S_A) ∨ 2 ≤ M.rk (F₂ ∩ S_B) := by omega
          rcases h2_ge with hgeA | hgeB
          · by_cases h3A : M.rk (F₁ ∩ S_A) = 3
            · have hSAF1 : S_A ⊆ F₁ := (M.eq_of_subset_of_rk_eq (M.isFlat_inter hf1.1 hSA)
                Finset.inter_subset_right (by omega)) ▸ Finset.inter_subset_left
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inl (Finset.subset_inter hSAF1 h2A)⟩
            · have hleA : M.rk (F₁ ∩ S_A) ≤ 3 := hrA ▸ M.rk_mono Finset.inter_subset_right
              have hr2A : M.rk (F₁ ∩ S_A) = 2 := by omega
              have hneA : (F₁ ∩ S_A).Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hr2A; omega
              obtain ⟨x, hx⟩ := hneA
              have hxnotB : x ∉ S_B := fun hxB => Finset.notMem_empty x
                (hi ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hxB⟩)
              have hge4 : 4 ≤ M.rk ((F₁ ∩ S_A) ∪ S_B) := by
                have hlt := hSB x hxnotB
                have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S_B hx) Finset.subset_union_right)
                omega
              have hle4 : M.rk ((F₁ ∩ S_A) ∪ S_B) ≤ 4 := r1 ▸ M.rk_mono (Finset.union_subset Finset.inter_subset_left h1B)
              have hstar : F₁ ∩ S_A ∈ LAstar := (mem_starLines_iff M).mpr
                ⟨M.isFlat_inter hf1.1 hSA, Finset.inter_subset_right, hr2A, by omega⟩
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1,
                Or.inr (Or.inr (Or.inl ⟨F₁ ∩ S_A, hstar, hI_eq.symm ▸ Finset.subset_union_left⟩))⟩
          · by_cases h3B : M.rk (F₂ ∩ S_B) = 3
            · have hSBF2 : S_B ⊆ F₂ := (M.eq_of_subset_of_rk_eq (M.isFlat_inter hf2.1 hSB)
                Finset.inter_subset_right (by omega)) ▸ Finset.inter_subset_left
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inl (Finset.subset_inter h1B hSBF2))⟩
            · have hleB : M.rk (F₂ ∩ S_B) ≤ 3 := hrB ▸ M.rk_mono Finset.inter_subset_right
              have hr2B : M.rk (F₂ ∩ S_B) = 2 := by omega
              have hneB : (F₂ ∩ S_B).Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hr2B; omega
              obtain ⟨y, hy⟩ := hneB
              have hynotA : y ∉ S_A := fun hyA => Finset.notMem_empty y
                (hi ▸ Finset.mem_inter.mpr ⟨hyA, (Finset.mem_inter.mp hy).2⟩)
              have hge4 : 4 ≤ M.rk ((F₂ ∩ S_B) ∪ S_A) := by
                have hlt := hSA y hynotA
                have := M.rk_mono (Finset.insert_subset (Finset.mem_union_left S_A hy) Finset.subset_union_right)
                omega
              have hle4 : M.rk ((F₂ ∩ S_B) ∪ S_A) ≤ 4 := r2 ▸ M.rk_mono (Finset.union_subset Finset.inter_subset_left h2A)
              have hstar : F₂ ∩ S_B ∈ LBstar := (mem_starLines_iff M).mpr
                ⟨M.isFlat_inter hf2.1 hSB, Finset.inter_subset_right, hr2B, by omega⟩
              exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1,
                Or.inr (Or.inr (Or.inr ⟨F₂ ∩ S_B, hstar, hI_eq.symm ▸ Finset.subset_union_right⟩))⟩
        · exact (hmem_MC _).mpr ⟨M.isFlat_inter hf1.1 hf2.1, Or.inr (Or.inl (Finset.subset_inter h1B h2B))⟩
    intro F₁ hF₁ F₂ hF₂ hmod
    rcases le_total (M.rk F₂) (M.rk F₁) with hle | hle
    · exact hmod_ord F₁ hF₁ F₂ hF₂ hle hmod
    · rw [Finset.inter_comm]
      exact hmod_ord F₂ hF₂ F₁ hF₁ hle (by rw [Finset.union_comm, Finset.inter_comm]; omega)
  -- Construct `M' := crapoExt M MC` and reduce to Case 1!
  let M' := crapoExt M MC hMC_up hMC_mod
  have hS_A_mc : S_A ∈ MC := (hmem_MC S_A).mpr ⟨hSA, Or.inl Finset.Subset.rfl⟩
  have hS_B_mc : S_B ∈ MC := (hmem_MC S_B).mpr ⟨hSB, Or.inr (Or.inl Finset.Subset.rfl)⟩
  have huniv_mc : Finset.univ ∈ MC := hMC_up S_A Finset.univ hS_A_mc M.isFlat_univ (Finset.subset_univ S_A)
  have hS' : M'.IsSimple := crapoExt_isSimple M hS MC hMC_up hMC_mod hMC_rk2
  have hr' : M'.rank = 5 := by rw [crapoExt_rank M MC hMC_up hMC_mod huniv_mc, hr]
  let S_A' : Finset (Option α) := insert none (S_A.image some)
  let S_B' : Finset (Option α) := insert none (S_B.image some)
  have hstripA : stripOpt S_A' = S_A := by ext x; simp [S_A', stripOpt]
  have hstripB : stripOpt S_B' = S_B := by ext x; simp [S_B', stripOpt]
  have hrA' : M'.rk S_A' = 3 := by
    change (if none ∈ S_A' then if M.cl (stripOpt S_A') ∈ MC then M.rk (stripOpt S_A')
      else M.rk (stripOpt S_A') + 1 else M.rk (stripOpt S_A')) = 3
    have hcl : M.cl S_A = S_A := Finset.Subset.antisymm (M.cl_subset_of_isFlat hSA Finset.Subset.rfl) (M.subset_cl S_A)
    simp [S_A', hstripA, hcl, hS_A_mc, hrA]
  have hrB' : M'.rk S_B' = 3 := by
    change (if none ∈ S_B' then if M.cl (stripOpt S_B') ∈ MC then M.rk (stripOpt S_B')
      else M.rk (stripOpt S_B') + 1 else M.rk (stripOpt S_B')) = 3
    have hcl : M.cl S_B = S_B := Finset.Subset.antisymm (M.cl_subset_of_isFlat hSB Finset.Subset.rfl) (M.subset_cl S_B)
    simp [S_B', hstripB, hcl, hS_B_mc, hrB]
  have hSA' : M'.IsFlat S_A' := by
    intro z hz
    cases z with
    | none => exact (hz (Finset.mem_insert_self none _)).elim
    | some x =>
      have hxnot : x ∉ S_A := fun h => hz (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some h))
      have hst : stripOpt (insert (some x) S_A') = insert x S_A := by
        ext y; simp only [stripOpt, S_A', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image, Option.some.injEq]
        constructor
        · rintro (rfl | h | ⟨w, hw, hw'⟩)
          · exact Or.inl rfl
          · exact (Option.some_ne_none y h).elim
          · exact Or.inr (hw' ▸ hw)
        · rintro (rfl | hy)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      have hge : M.rk (insert x S_A) ≤ M'.rk (insert (some x) S_A') := by
        change M.rk (insert x S_A) ≤ (if none ∈ insert (some x) S_A' then
          if M.cl (stripOpt (insert (some x) S_A')) ∈ MC then M.rk (stripOpt (insert (some x) S_A'))
          else M.rk (stripOpt (insert (some x) S_A')) + 1
          else M.rk (stripOpt (insert (some x) S_A')))
        rw [hst]; split_ifs <;> omega
      have hlt := hSA x hxnot
      omega
  have hSB' : M'.IsFlat S_B' := by
    intro z hz
    cases z with
    | none => exact (hz (Finset.mem_insert_self none _)).elim
    | some x =>
      have hxnot : x ∉ S_B := fun h => hz (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some h))
      have hst : stripOpt (insert (some x) S_B') = insert x S_B := by
        ext y; simp only [stripOpt, S_B', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image, Option.some.injEq]
        constructor
        · rintro (rfl | h | ⟨w, hw, hw'⟩)
          · exact Or.inl rfl
          · exact (Option.some_ne_none y h).elim
          · exact Or.inr (hw' ▸ hw)
        · rintro (rfl | hy)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      have hge : M.rk (insert x S_B) ≤ M'.rk (insert (some x) S_B') := by
        change M.rk (insert x S_B) ≤ (if none ∈ insert (some x) S_B' then
          if M.cl (stripOpt (insert (some x) S_B')) ∈ MC then M.rk (stripOpt (insert (some x) S_B'))
          else M.rk (stripOpt (insert (some x) S_B')) + 1
          else M.rk (stripOpt (insert (some x) S_B')))
        rw [hst]; split_ifs <;> omega
      have hlt := hSB x hxnot
      omega
  have hu'opt : S_A' ∪ S_B' = Finset.univ := by
    ext z
    cases z with
    | none => simp [S_A']
    | some x =>
      simp only [S_A', S_B', Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Option.some.injEq, Finset.mem_univ, iff_true]
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with hxA | hxB
      · exact Or.inl (Or.inr ⟨x, hxA, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hxB, rfl⟩)
  have hi'opt : S_A' ∩ S_B' = {none} := by
    ext z
    cases z with
    | none => simp [S_A', S_B']
    | some x =>
      simp only [S_A', S_B', Finset.mem_inter, Finset.mem_insert, Finset.mem_image,
        Option.some.injEq, Finset.mem_singleton, Option.some_ne_none, false_or, iff_false, not_and]
      rintro ⟨w1, hw1, rfl⟩ ⟨w2, hw2, hw2eq⟩
      exact Finset.notMem_empty w1 (hi ▸ Finset.mem_inter.mpr ⟨hw1, hw2eq ▸ hw2⟩)
  have hrA'_er : M'.rk (S_A'.erase none) = 3 := by
    have hnot : none ∉ S_A'.erase none := Finset.notMem_erase none S_A'
    have hst : stripOpt (S_A'.erase none) = S_A := by ext x; simp [S_A', stripOpt]
    change (if none ∈ S_A'.erase none then _ else M.rk (stripOpt (S_A'.erase none))) = 3
    simp [hnot, hst, hrA]
  have hrB'_er : M'.rk (S_B'.erase none) = 3 := by
    have hnot : none ∉ S_B'.erase none := Finset.notMem_erase none S_B'
    have hst : stripOpt (S_B'.erase none) = S_B := by ext x; simp [S_B', stripOpt]
    change (if none ∈ S_B'.erase none then _ else M.rk (stripOpt (S_B'.erase none))) = 3
    simp [hnot, hst, hrB]
  have hdisc' := simple_rank5_parallel_conn_disc_nonneg M' hS' hr' hSA' hSB' hrA' hrB' hu'opt hi'opt
  have hnc : M'.rk (Finset.univ.erase none) = 5 := by
    have hnot : none ∉ (Finset.univ : Finset (Option α)).erase none := Finset.notMem_erase none _
    have hst : stripOpt ((Finset.univ : Finset (Option α)).erase none) = Finset.univ := by
      ext x; simp [stripOpt]
    change (if none ∈ (Finset.univ : Finset (Option α)).erase none then _
      else M.rk (stripOpt ((Finset.univ : Finset (Option α)).erase none))) = 5
    simp [hnot, hst]; exact hr
  have hz1_eq : (del M' none).zPoly.coeff 1 = M'.zPoly.coeff 1 :=
    z1_del_eq_of_hyps_survive M' hS' hr' none hnc fun H hH => by
      have hh := Finset.mem_filter.mp hH
      exact parConn_hyp_survives_del M' hS' hr' hSA' hSB' hrA' hrB' hrA'_er hrB'_er hu'opt hi'opt
        ((M'.mem_flats_iff).mp hh.1) hh.2
  have hgam_le := simple_rank5_gamma2_del_ge M' hS' hr' hnc
  have hzp_eq : (del M' none).zPoly = M.zPoly := crapoExt_del_zPoly M MC hMC_up hMC_mod
  rw [hzp_eq] at hz1_eq hgam_le
  rw [hz1_eq]
  linarith

/-- **Section 5.2 (All Two-Plane Unions):** For every simple rank-5 matroid `M` with
`M.IsTwoPlaneUnion`, `0 ≤ Δ₅(M)`. -/
theorem simple_rank5_twoPlane_disc_nonneg (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    (htp : M.IsTwoPlaneUnion) :
    0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  rcases htp with ⟨S_A, S_B, hSA, hSB, hrA, hrB, hu⟩
  have hsubm := M.rk_submod S_A S_B
  rw [hu, hrA, hrB] at hsubm
  change M.rank + M.rk (S_A ∩ S_B) ≤ 3 + 3 at hsubm
  have hle1 : M.rk (S_A ∩ S_B) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hi : S_A ∩ S_B = ∅ := (simple_rk_eq_zero_iff M hS (M.isFlat_inter hSA hSB)).mp h0
    exact simple_rank5_disjoint_twoPlane_disc_nonneg M hS hr hSA hSB hrA hrB hu hi
  · obtain ⟨p, hp⟩ := (simple_rk_eq_one_iff M hS (M.isFlat_inter hSA hSB)).mp h1
    exact simple_rank5_parallel_conn_disc_nonneg M hS hr hSA hSB hrA hrB hu hp

end CrapoAndCase2

end ZmRank5RealRoots
