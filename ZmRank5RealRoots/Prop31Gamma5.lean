module

public import ZmRank5RealRoots.Rank3Base
public import ZmRank5RealRoots.Simplification

/-!
# Single-Element Deletion, Coloop Decomposition, and Elementary `γ₂ ≥ 0` (Ranks `4` and `5`)

Proves:
1. Single-element deletion `del M e : FinMatroid {x : α // x ≠ e}` and exact flat bijection
   between surviving rank-`k` flats of `M` and rank-`k` flats of `M \ e`.
2. Exact coloop reductions:
   - Rank `4`: `γ₂(M) = 0` when `M` has a coloop.
   - Rank `5`: `z₁(M) = z₁(M') + 1` and `z₂(M) = z₂(M') + z₁(M')` (hence `γ₂(M) = γ₂(M')`
     and `Δ₅(M) = Δ₄(M')`) when `M` has a coloop `e` and `M' = del M e`.
3. Exact single-point deletion identities for rank-`4` `γ₂(M) ≥ 0` and rank-`5` `γ₂(M) ≥ 0`
   (**Proposition 3.1, Eq. (1)**), yielding `zPoly_rank5_gamma2_nonneg` unconditionally.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section DeletionAndGamma

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Embed a subset of `{x : α // x ≠ e}` into `α`. -/
def embDel (e : α) (A : Finset {x : α // x ≠ e}) : Finset α :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Restrict a subset `F : Finset α` to `{x : α // x ≠ e}`. -/
def restrictDel (e : α) (F : Finset α) : Finset {x : α // x ≠ e} :=
  Finset.univ.filter (fun y => y.1 ∈ F)

lemma embDel_restrictDel (e : α) (F : Finset α) :
    embDel e (restrictDel e F) = F.erase e := by
  ext x
  simp only [embDel, restrictDel, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_erase]
  constructor
  · rintro ⟨⟨y, hy⟩, hyF, rfl⟩; exact ⟨hy, hyF⟩
  · rintro ⟨hx, hxF⟩; exact ⟨⟨x, hx⟩, hxF, rfl⟩

lemma restrictDel_embDel (e : α) (A : Finset {x : α // x ≠ e}) :
    restrictDel e (embDel e A) = A := by
  ext ⟨x, hx⟩
  simp [embDel, restrictDel]

lemma embDel_univ (e : α) :
    embDel e (Finset.univ : Finset {x : α // x ≠ e}) = Finset.univ.erase e := by
  ext x
  simp only [embDel, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    Finset.mem_erase, and_true]
  exact ⟨fun ⟨⟨_, hy⟩, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
lemma embDel_subset_iff (e : α) (A B : Finset {x : α // x ≠ e}) :
    embDel e A ⊆ embDel e B ↔ A ⊆ B := by
  simp [embDel]

omit [Fintype α] in
lemma embDel_insert (e : α) (x : {x : α // x ≠ e}) (A : Finset {x : α // x ≠ e}) :
    embDel e (insert x A) = insert x.1 (embDel e A) := by
  simp [embDel]

omit [Fintype α] in
lemma embDel_union (e : α) (A B : Finset {x : α // x ≠ e}) :
    embDel e (A ∪ B) = embDel e A ∪ embDel e B := by
  ext y; simp [embDel]; exact exists_or

omit [Fintype α] in
lemma embDel_inter (e : α) (A B : Finset {x : α // x ≠ e}) :
    embDel e (A ∩ B) = embDel e A ∩ embDel e B := by
  ext y
  simp only [embDel, Finset.mem_map, Finset.mem_inter, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, ⟨hzA, hzB⟩, rfl⟩; exact ⟨⟨z, hzA, rfl⟩, ⟨z, hzB, rfl⟩⟩
  · rintro ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩
    have : z₁ = z₂ := Subtype.ext heq.symm
    exact ⟨z₁, ⟨hz₁, this ▸ hz₂⟩, rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma notMem_embDel (e : α) (A : Finset {x : α // x ≠ e}) : e ∉ embDel e A := by
  simp [embDel]

omit [Fintype α] [DecidableEq α] in
lemma embDel_card (e : α) (A : Finset {x : α // x ≠ e}) : (embDel e A).card = A.card := by
  simp [embDel]

/-- Single-element deletion `M \ e` on `{x : α // x ≠ e}`. -/
def del (M : FinMatroid α) (e : α) : FinMatroid {x : α // x ≠ e} where
  rk A := M.rk (embDel e A)
  rk_le_card A := by simpa [embDel] using M.rk_le_card (embDel e A)
  rk_mono _ _ hAB := M.rk_mono ((embDel_subset_iff e _ _).mpr hAB)
  rk_submod A B := by
    simpa [embDel_union, embDel_inter] using M.rk_submod (embDel e A) (embDel e B)

lemma del_isSimple (M : FinMatroid α) (e : α) (hS : M.IsSimple) : (del M e).IsSimple := by
  intro A hA
  change M.rk (embDel e A) = A.card
  rw [hS (embDel e A) (by rw [embDel_card]; exact hA), embDel_card]

lemma del_rank (M : FinMatroid α) (e : α) : (del M e).rank = M.rk (Finset.univ.erase e) := by
  change M.rk (embDel e Finset.univ) = M.rk (Finset.univ.erase e)
  rw [embDel_univ]

lemma del_isFlat_restrict (M : FinMatroid α) (e : α) {F : Finset α}
    (hF : M.IsFlat F) (hrk : M.rk (F.erase e) = M.rk F) :
    (del M e).IsFlat (restrictDel e F) := by
  intro x hx
  have hxF : x.1 ∉ F := fun h => hx (by simp [restrictDel, h])
  change M.rk (embDel e (restrictDel e F)) < M.rk (embDel e (insert x (restrictDel e F)))
  rw [embDel_insert, embDel_restrictDel, hrk]
  by_cases heF : e ∈ F
  · have hcl : e ∈ M.cl (F.erase e) := (M.mem_cl_iff).mpr (by rw [Finset.insert_erase heF, hrk])
    have hcl2 : e ∈ M.cl (insert x.1 (F.erase e)) :=
      M.cl_subset_of_isFlat (M.isFlat_cl _)
        ((Finset.subset_insert x.1 _).trans (M.subset_cl _)) hcl
    have hFeq : insert x.1 F ⊆ M.cl (insert x.1 (F.erase e)) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyF
      · exact M.subset_cl _ (Finset.mem_insert_self x.1 _)
      · by_cases hye : y = e
        · exact hye ▸ hcl2
        · exact M.subset_cl _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hye, hyF⟩))
    have hge : M.rk (insert x.1 F) ≤ M.rk (insert x.1 (F.erase e)) := by
      rw [← M.rk_cl (insert x.1 (F.erase e))]; exact M.rk_mono hFeq
    have hlt := hF x.1 hxF
    omega
  · rw [Finset.erase_eq_of_notMem heF]
    exact hF x.1 hxF

lemma cl_embDel_restrict (M : FinMatroid α) (e : α) {G : Finset {x : α // x ≠ e}}
    (hG : (del M e).IsFlat G) :
    restrictDel e (M.cl (embDel e G)) = G := by
  ext x
  simp only [restrictDel, Finset.mem_filter, Finset.mem_univ, true_and, M.mem_cl_iff]
  constructor
  · intro hreq
    by_contra hxG
    have hlt := hG x hxG
    change M.rk (embDel e G) < M.rk (embDel e (insert x G)) at hlt
    rw [embDel_insert] at hlt
    omega
  · intro hxG
    rw [Finset.insert_eq_of_mem (by simp [embDel, hxG])]

/-- Number of lines (rank-2 flats) of `M` contained in `F`. -/
noncomputable def linesIn (M : FinMatroid α) (F : Finset α) : ℕ :=
  (M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ F)).card

/-- Number of 2-point lines containing `e` contained in `F`. -/
noncomputable def twoLinesThruIn (M : FinMatroid α) (e : α) (F : Finset α) : ℕ :=
  (M.flats.filter (fun L => M.rk L = 2 ∧ e ∈ L ∧ L.card = 2 ∧ L ⊆ F)).card

/-- Exact surviving-lines count inside any surviving flat `F` of `M`. -/
lemma surviving_lines_in_flat (M : FinMatroid α) (e : α) (hS : M.IsSimple)
    {F : Finset α} (hF : M.IsFlat F) (_hrk : M.rk (F.erase e) = M.rk F) :
    linesIn (del M e) (restrictDel e F) + twoLinesThruIn M e F = linesIn M F := by
  have hpart :
      linesIn M F =
        (M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ F ∧ M.rk (L.erase e) = 2)).card +
        (M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ F ∧ M.rk (L.erase e) ≠ 2)).card := by
    unfold linesIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext L; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
  have h1 :
      (M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ F ∧ M.rk (L.erase e) = 2)).card =
        linesIn (del M e) (restrictDel e F) := by
    unfold linesIn
    refine Finset.card_bij (fun L _ => restrictDel e L) ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_filter, M.mem_flats_iff] at hL
      rw [Finset.mem_filter, (del M e).mem_flats_iff]
      refine ⟨del_isFlat_restrict M e hL.1 (by omega),
        by change M.rk (embDel e (restrictDel e L)) = 2; rw [embDel_restrictDel, hL.2.2.2], ?_⟩
      intro x hx; simp only [restrictDel, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hL.2.2.1 hx
    · intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_filter, M.mem_flats_iff] at hL₁ hL₂
      have her : L₁.erase e = L₂.erase e := by
        rw [← embDel_restrictDel e L₁, ← embDel_restrictDel e L₂, heq]
      have hc1 : M.cl (L₁.erase e) = L₁ :=
        M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hL₁.1 (Finset.erase_subset e L₁))
          (by rw [M.rk_cl, hL₁.2.2.2, hL₁.2.1])
      have hc2 : M.cl (L₂.erase e) = L₂ :=
        M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hL₂.1 (Finset.erase_subset e L₂))
          (by rw [M.rk_cl, hL₂.2.2.2, hL₂.2.1])
      rw [← hc1, ← hc2, her]
    · intro L' hL'
      rw [Finset.mem_filter, (del M e).mem_flats_iff] at hL'
      refine ⟨M.cl (embDel e L'), ?_, cl_embDel_restrict M e hL'.1⟩
      rw [Finset.mem_filter, M.mem_flats_iff]
      have hsubF : embDel e L' ⊆ F := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨z, hzL', rfl⟩
        exact (Finset.mem_filter.mp (hL'.2.2 hzL')).2
      refine ⟨M.isFlat_cl _, by rw [M.rk_cl]; exact hL'.2.1, M.cl_subset_of_isFlat hF hsubF, ?_⟩
      rw [← embDel_restrictDel e (M.cl (embDel e L')), cl_embDel_restrict M e hL'.1]
      exact hL'.2.1
  have h2 :
      M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ F ∧ M.rk (L.erase e) ≠ 2) =
        M.flats.filter (fun L => M.rk L = 2 ∧ e ∈ L ∧ L.card = 2 ∧ L ⊆ F) := by
    ext L
    simp only [Finset.mem_filter, M.mem_flats_iff]
    constructor
    · rintro ⟨hL, hrL, hLF, hne2⟩
      have heL : e ∈ L := by
        by_contra hnot; rw [Finset.erase_eq_of_notMem hnot] at hne2; exact hne2 hrL
      have hLcard : 2 ≤ L.card := by have := M.rk_le_card L; omega
      have hcard_le2 : L.card ≤ 2 := by
        by_contra hgt
        have her_ge2 : 2 ≤ (L.erase e).card := by rw [Finset.card_erase_of_mem heL]; omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.erase e).card)
        have hsub : ({x, y} : Finset α) ⊆ L.erase e :=
          Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
        have hge2 : 2 ≤ M.rk (L.erase e) := by
          have := M.rk_mono hsub
          rw [hS {x, y} (by rw [Finset.card_pair hxy]), Finset.card_pair hxy] at this; exact this
        have hle2 : M.rk (L.erase e) ≤ 2 := hrL ▸ M.rk_mono (Finset.erase_subset e L)
        exact hne2 (by omega)
      exact ⟨hL, hrL, heL, by omega, hLF⟩
    · rintro ⟨hL, hrL, heL, hcard, hLF⟩
      refine ⟨hL, hrL, hLF, ?_⟩
      have h1' : (L.erase e).card = 1 := by rw [Finset.card_erase_of_mem heL]; omega
      have hle : M.rk (L.erase e) ≤ 1 := h1' ▸ M.rk_le_card (L.erase e)
      omega
  unfold twoLinesThruIn
  rw [hpart, h1, h2]

/-- If `F` is a collapsing flat (`e ∈ F`, `M.rk (F.erase e) + 1 = M.rk F`), then `F.erase e` is
a flat of `M`, every line `L ⊆ F` containing `e` is a 2-point line `{e, x}` (`x ∈ F.erase e`),
and `linesIn M F = linesIn M (F.erase e) + twoLinesThruIn M e F`. -/
lemma collapsing_flat_lines (M : FinMatroid α) (e : α) (hS : M.IsSimple)
    {F : Finset α} (hF : M.IsFlat F) (heF : e ∈ F) (hcoll : M.rk (F.erase e) + 1 = M.rk F) :
    M.IsFlat (F.erase e) ∧
    twoLinesThruIn M e F = (F.erase e).card ∧
    linesIn M F = linesIn M (F.erase e) + twoLinesThruIn M e F := by
  have hFer_flat : M.IsFlat (F.erase e) := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; rw [Finset.insert_erase heF]; omega
    · have hxF : x ∉ F := fun h => hx (Finset.mem_erase.mpr ⟨hxe, h⟩)
      have hsub := M.rk_submod (insert x (F.erase e)) F
      have hunion : insert x (F.erase e) ∪ F = insert x F := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | ⟨_, hyF⟩) | hyF) <;> simp [*]
        · rintro (rfl | hyF)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hyF
      have hinter : F.erase e ⊆ insert x (F.erase e) ∩ F :=
        Finset.subset_inter (Finset.subset_insert x _) (Finset.erase_subset e F)
      have hle_i : M.rk (F.erase e) ≤ M.rk (insert x (F.erase e) ∩ F) := M.rk_mono hinter
      have hltF := hF x hxF
      rw [hunion] at hsub
      omega
  have hpair_line : ∀ x ∈ F.erase e, M.IsFlat ({e, x} : Finset α) := by
    intro x hx y hy
    have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
    have hrk2 : M.rk ({e, x} : Finset α) = 2 := by
      rw [hS {e, x} (by rw [Finset.card_pair hxe.symm]), Finset.card_pair hxe.symm]
    rw [hrk2]
    by_contra hle
    have hge : 2 ≤ M.rk (insert y ({e, x} : Finset α)) :=
      hrk2 ▸ M.rk_mono (Finset.subset_insert y _)
    have heq2 : M.rk (insert y ({e, x} : Finset α)) = 2 := by omega
    have hycl : y ∈ M.cl ({e, x} : Finset α) := (M.mem_cl_iff).mpr (by rw [heq2, hrk2])
    have hyF : y ∈ F :=
      M.cl_subset_of_isFlat hF (Finset.insert_subset heF (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hx).2)) hycl
    have hye : y ≠ e := fun h => hy (by simp [h])
    have hyx : y ≠ x := fun h => hy (by simp [h])
    have hyFer : y ∈ F.erase e := Finset.mem_erase.mpr ⟨hye, hyF⟩
    have hcl_xy : M.rk (insert e ({x, y} : Finset α)) = 2 := by
      have hset : insert e ({x, y} : Finset α) = insert y ({e, x} : Finset α) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset, heq2]
    have hxy2 : M.rk ({x, y} : Finset α) = 2 := by
      rw [hS {x, y} (by rw [Finset.card_pair hyx.symm]), Finset.card_pair hyx.symm]
    have hecl : e ∈ M.cl ({x, y} : Finset α) := (M.mem_cl_iff).mpr (by rw [hcl_xy, hxy2])
    have heFer : e ∈ F.erase e :=
      M.cl_subset_of_isFlat hFer_flat (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hyFer)) hecl
    exact (Finset.mem_erase.mp heFer).1 rfl
  have h2card : (F.erase e).card = twoLinesThruIn M e F := by
    unfold twoLinesThruIn
    refine Finset.card_bij (fun x _ => ({e, x} : Finset α)) ?_ ?_ ?_
    · intro x hx
      have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
      rw [Finset.mem_filter, M.mem_flats_iff]
      exact ⟨hpair_line x hx,
        by rw [hS {e, x} (by rw [Finset.card_pair hxe.symm]), Finset.card_pair hxe.symm],
        Finset.mem_insert_self e {x}, Finset.card_pair hxe.symm,
        Finset.insert_subset heF (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hx).2)⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ ≠ e := (Finset.mem_erase.mp hx₁).1
      have hmem : x₁ ∈ ({e, x₂} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)
      rcases Finset.mem_insert.mp hmem with h | h
      · exact (h1 h).elim
      · exact Finset.mem_singleton.mp h
    · intro L hL
      rw [Finset.mem_filter, M.mem_flats_iff] at hL
      have h1 : (L.erase e).card = 1 := by rw [Finset.card_erase_of_mem hL.2.2.1]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxL : x ∈ L.erase e := by rw [hx]; exact Finset.mem_singleton_self x
      refine ⟨x, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxL).1, hL.2.2.2.2 (Finset.mem_erase.mp hxL).2⟩, ?_⟩
      rw [← Finset.insert_erase hL.2.2.1, hx]
  have hsplit : linesIn M F = linesIn M (F.erase e) + twoLinesThruIn M e F := by
    unfold linesIn twoLinesThruIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext L
      simp only [Finset.mem_union, Finset.mem_filter, M.mem_flats_iff]
      constructor
      · rintro ⟨hL, hrL, hLF⟩
        by_cases heL : e ∈ L
        · right
          have hLge2 : 2 ≤ L.card := by have := M.rk_le_card L; omega
          have hne_er : (L.erase e).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem heL]; omega)
          obtain ⟨x, hx⟩ := hne_er
          have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
          have hxF : x ∈ F.erase e := Finset.mem_erase.mpr ⟨hxe, hLF (Finset.mem_erase.mp hx).2⟩
          have hsub : ({e, x} : Finset α) ⊆ L :=
            Finset.insert_subset heL (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hx).2)
          have hEq : ({e, x} : Finset α) = L :=
            M.eq_of_subset_of_rk_eq (hpair_line x hxF) hsub
              (by rw [hS {e, x} (by rw [Finset.card_pair hxe.symm]), Finset.card_pair hxe.symm, hrL])
          exact ⟨hL, hrL, heL, by rw [← hEq, Finset.card_pair hxe.symm], hLF⟩
        · left
          refine ⟨hL, hrL, fun y hy => Finset.mem_erase.mpr ⟨fun h => heL (h ▸ hy), hLF hy⟩⟩
      · rintro (⟨hL, hrL, hLF⟩ | ⟨hL, hrL, _, _, hLF⟩)
        · exact ⟨hL, hrL, hLF.trans (Finset.erase_subset e F)⟩
        · exact ⟨hL, hrL, hLF⟩
    · refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
      have he1 : e ∉ L := fun h => (Finset.mem_erase.mp ((Finset.mem_filter.mp h1).2.2 h)).1 rfl
      exact he1 (Finset.mem_filter.mp h2).2.2.1
  exact ⟨hFer_flat, h2card.symm, hsplit⟩

/-! ### 2. Explicit Flat Formulas for `z₁, z₂, γ₂` in Simple Rank 4 and Rank 5 -/

lemma simple_slice_eq_filter (M : FinMatroid α) (hS : M.IsSimple) (k : ℕ) :
    M.slice M.botFlat Finset.univ k = M.flats.filter (fun F => M.rk F = k) := by
  ext F
  simp only [M.mem_slice_iff, M.botFlat_eq_empty_of_isSimple hS, Finset.empty_subset,
    Finset.subset_univ, true_and, M.rk_empty, zero_add, Finset.mem_filter, M.mem_flats_iff]

lemma simple_slice_above_eq_filter (M : FinMatroid α) {F : Finset α} (d : ℕ) :
    M.slice F Finset.univ d = M.flats.filter (fun G => M.rk G = M.rk F + d ∧ F ⊆ G) := by
  ext G
  simp only [M.mem_slice_iff, Finset.subset_univ, true_and, Finset.mem_filter, M.mem_flats_iff]
  tauto

lemma simple_rank1_flats (M : FinMatroid α) (hS : M.IsSimple) :
    M.flats.filter (fun P => M.rk P = 1) = Finset.univ.image (fun x : α => ({x} : Finset α)) := by
  ext P
  simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hP, hrP⟩
    have hne : P.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, M.rk_empty] at hrP; omega
    obtain ⟨x, hxP⟩ := hne
    refine ⟨x, ?_⟩
    have hfx : M.IsFlat ({x} : Finset α) := by
      intro y hy
      have hyx : y ≠ x := fun h => hy (by simp [h])
      rw [hS {x} (by simp), Finset.card_singleton,
        hS (insert y {x}) (by rw [Finset.card_pair hyx]), Finset.card_pair hyx]
      omega
    exact M.eq_of_subset_of_rk_eq hfx (Finset.singleton_subset_iff.mpr hxP)
      (by rw [hS {x} (by simp), Finset.card_singleton, hrP])
  · rintro ⟨x, rfl⟩
    refine ⟨fun y hy => ?_, by rw [hS {x} (by simp), Finset.card_singleton]⟩
    have hyx : y ≠ x := fun h => hy (by simp [h])
    rw [hS {x} (by simp), Finset.card_singleton,
      hS (insert y {x}) (by rw [Finset.card_pair hyx]), Finset.card_pair hyx]
    omega

/-- Double-counting for simple rank-4 `γ₂(M) = z₂(M) - 2 z₁(M) + 2`. -/
lemma simple_rank4_gamma2_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4) :
    M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 =
      2 + (∑ H ∈ M.flats.filter (fun H => M.rk H = 3), ((H.card : ℤ) - 2)) -
          (∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((L.card : ℤ) - 1)) := by
  rw [M.zPoly_coeff_one (by omega), M.zPoly_coeff_two (by omega), hr]
  simp only [Nat.reduceSub, simple_slice_eq_filter M hS]
  have hsum3 :
      ∑ P ∈ M.flats.filter (fun P => M.rk P = 1), ((M.slice P Finset.univ 2).card : ℤ) =
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), (H.card : ℤ) := by
    rw [simple_rank1_flats M hS, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    calc ∑ x : α, ((M.slice ({x} : Finset α) Finset.univ 2).card : ℤ)
          = ∑ x : α, ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), (if x ∈ H then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (M.flats.filter (fun H => M.rk H = 3)).filter (fun H => x ∈ H) =
                M.slice ({x} : Finset α) Finset.univ 2 := by
              ext H
              simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff,
                hS {x} (by simp), Finset.card_singleton, Finset.singleton_subset_iff]
              norm_num; tauto
            rw [hset]
        _ = ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), ∑ x : α, (if x ∈ H then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), (H.card : ℤ) := by
            refine Finset.sum_congr rfl fun H _ => ?_
            simp
  have hsum2 :
      ∑ P ∈ M.flats.filter (fun P => M.rk P = 1), ((M.slice P Finset.univ 1).card : ℤ) =
        ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (L.card : ℤ) := by
    rw [simple_rank1_flats M hS, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    calc ∑ x : α, ((M.slice ({x} : Finset α) Finset.univ 1).card : ℤ)
          = ∑ x : α, ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (if x ∈ L then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (M.flats.filter (fun L => M.rk L = 2)).filter (fun L => x ∈ L) =
                M.slice ({x} : Finset α) Finset.univ 1 := by
              ext L
              simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff,
                hS {x} (by simp), Finset.card_singleton, Finset.singleton_subset_iff]
              norm_num; tauto
            rw [hset]
        _ = ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ∑ x : α, (if x ∈ L then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (L.card : ℤ) := by
            refine Finset.sum_congr rfl fun L _ => ?_
            simp
  rw [Finset.sum_sub_distrib, hsum3, hsum2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Double-counting for simple rank-5 `γ₂(M) = z₂(M) - 3 z₁(M) + 5`. -/
lemma simple_rank5_gamma2_eq (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5) :
    M.zPoly.coeff 2 - 3 * M.zPoly.coeff 1 + 5 =
      5 + (∑ H ∈ M.flats.filter (fun H => M.rk H = 4), ((linesIn M H : ℤ) - 3)) -
          (∑ P ∈ M.flats.filter (fun P => M.rk P = 3), ((linesIn M P : ℤ) - 1)) := by
  rw [M.zPoly_coeff_one (by omega), M.zPoly_coeff_two (by omega), hr]
  simp only [Nat.reduceSub, simple_slice_eq_filter M hS]
  have hsum4 :
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((M.slice L Finset.univ 2).card : ℤ) =
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (linesIn M H : ℤ) := by
    calc ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((M.slice L Finset.univ 2).card : ℤ)
          = ∑ L ∈ M.flats.filter (fun L => M.rk L = 2),
              ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (if L ⊆ H then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun L hL => ?_
            have hrL : M.rk L = 2 := (Finset.mem_filter.mp hL).2
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (M.flats.filter (fun H => M.rk H = 4)).filter (fun H => L ⊆ H) =
                M.slice L Finset.univ 2 := by
              ext H
              simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, hrL]
              norm_num; tauto
            rw [hset]
        _ = ∑ H ∈ M.flats.filter (fun H => M.rk H = 4),
              ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (if L ⊆ H then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (linesIn M H : ℤ) := by
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (M.flats.filter (fun L => M.rk L = 2)).filter (fun L => L ⊆ H) =
                M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ H) := by
              ext L; simp only [Finset.mem_filter]; tauto
            rw [hset]; rfl
  have hsum3 :
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((M.slice L Finset.univ 1).card : ℤ) =
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (linesIn M P : ℤ) := by
    calc ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((M.slice L Finset.univ 1).card : ℤ)
          = ∑ L ∈ M.flats.filter (fun L => M.rk L = 2),
              ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (if L ⊆ P then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun L hL => ?_
            have hrL : M.rk L = 2 := (Finset.mem_filter.mp hL).2
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (M.flats.filter (fun P => M.rk P = 3)).filter (fun P => L ⊆ P) =
                M.slice L Finset.univ 1 := by
              ext P
              simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, hrL]
              norm_num; tauto
            rw [hset]
        _ = ∑ P ∈ M.flats.filter (fun P => M.rk P = 3),
              ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (if L ⊆ P then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (linesIn M P : ℤ) := by
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (M.flats.filter (fun L => M.rk L = 2)).filter (fun L => L ⊆ P) =
                M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ P) := by
              ext L; simp only [Finset.mem_filter]; tauto
            rw [hset]; rfl
  rw [Finset.sum_sub_distrib, hsum4, hsum3, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### 3. Exact Coloop Reduction (Rank 4 and Rank 5) -/

lemma coloop_rk_insert (M : FinMatroid α) {e : α} (hcol : M.rk (Finset.univ.erase e) + 1 = M.rank)
    {A : Finset α} (heA : e ∉ A) :
    M.rk (insert e A) = M.rk A + 1 := by
  have hle := M.rk_insert_le_add_one A e
  have hsub := M.rk_submod (insert e A) (Finset.univ.erase e)
  have hunion : insert e A ∪ Finset.univ.erase e = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
    by_cases hxe : x = e
    · exact Or.inl (Or.inl hxe)
    · exact Or.inr ⟨hxe, trivial⟩
  have hinter : insert e A ∩ Finset.univ.erase e = A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨rfl | hxA, hne⟩
      · exact (hne rfl).elim
      · exact hxA
    · intro hxA; exact ⟨Or.inr hxA, fun h => heA (h ▸ hxA)⟩
  rw [hunion, hinter] at hsub
  change M.rank + M.rk A ≤ M.rk (insert e A) + M.rk (Finset.univ.erase e) at hsub
  omega

lemma coloop_flat_iff (M : FinMatroid α) {e : α} (hcol : M.rk (Finset.univ.erase e) + 1 = M.rank)
    (G : Finset {x : α // x ≠ e}) :
    ((del M e).IsFlat G ↔ M.IsFlat (embDel e G)) ∧
    ((del M e).IsFlat G ↔ M.IsFlat (insert e (embDel e G))) := by
  constructor
  · constructor
    · intro hG x hx
      by_cases hxe : x = e
      · rw [hxe, coloop_rk_insert M hcol (notMem_embDel e G)]; omega
      · have hxG : (⟨x, hxe⟩ : {y : α // y ≠ e}) ∉ G := fun h =>
          hx (Finset.mem_map.mpr ⟨⟨x, hxe⟩, h, rfl⟩)
        have hlt := hG ⟨x, hxe⟩ hxG
        change M.rk (embDel e G) < M.rk (embDel e (insert ⟨x, hxe⟩ G)) at hlt
        rwa [embDel_insert] at hlt
    · intro hF x hx
      have hxF : x.1 ∉ embDel e G := fun h => by
        rcases Finset.mem_map.mp h with ⟨y, hyG, hy⟩
        exact hx ((Subtype.ext hy) ▸ hyG)
      change M.rk (embDel e G) < M.rk (embDel e (insert x G))
      rw [embDel_insert]; exact hF x.1 hxF
  · constructor
    · intro hG x hx
      have hxe : x ≠ e := fun h => hx (by rw [h]; exact Finset.mem_insert_self e _)
      have hxG : (⟨x, hxe⟩ : {y : α // y ≠ e}) ∉ G := fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxe⟩, h, rfl⟩))
      have hlt := hG ⟨x, hxe⟩ hxG
      change M.rk (embDel e G) < M.rk (embDel e (insert ⟨x, hxe⟩ G)) at hlt
      rw [embDel_insert] at hlt
      dsimp only at hlt
      have h1 := coloop_rk_insert M hcol (notMem_embDel e G)
      have h2 := coloop_rk_insert M hcol (show e ∉ insert x (embDel e G) by
        simp [hxe.symm, notMem_embDel e G])
      rw [Finset.insert_comm] at h2
      omega
    · intro hF x hx
      have hxF : x.1 ∉ insert e (embDel e G) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨x.2, fun h => ?_⟩
        rcases Finset.mem_map.mp h with ⟨y, hyG, hy⟩
        exact hx ((Subtype.ext hy) ▸ hyG)
      have hlt := hF x.1 hxF
      have h1 := coloop_rk_insert M hcol (notMem_embDel e G)
      have h2 := coloop_rk_insert M hcol (show e ∉ insert x.1 (embDel e G) by
        simp [x.2.symm, notMem_embDel e G])
      rw [Finset.insert_comm] at h2
      change M.rk (embDel e G) < M.rk (embDel e (insert x G))
      rw [embDel_insert]
      omega

lemma coloop_rank_split (M : FinMatroid α) {e : α} (hcol : M.rk (Finset.univ.erase e) + 1 = M.rank)
    {k : ℕ} (hk : 1 ≤ k) :
    M.flats.filter (fun F => M.rk F = k) =
      ((del M e).flats.filter (fun G => (del M e).rk G = k)).image (embDel e) ∪
      ((del M e).flats.filter (fun G => (del M e).rk G = k - 1)).image (fun G => insert e (embDel e G)) := by
  ext F
  simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_union, Finset.mem_image,
    (del M e).mem_flats_iff]
  constructor
  · rintro ⟨hF, hrF⟩
    by_cases heF : e ∈ F
    · right
      have hcolF : M.rk (F.erase e) + 1 = M.rk F := by
        have := coloop_rk_insert M hcol (Finset.notMem_erase e F)
        rw [Finset.insert_erase heF] at this; omega
      have hFeq : insert e (embDel e (restrictDel e F)) = F := by
        rw [embDel_restrictDel, Finset.insert_erase heF]
      refine ⟨restrictDel e F, ⟨((coloop_flat_iff M hcol _).2).mpr (hFeq.symm ▸ hF), ?_⟩, hFeq⟩
      change M.rk (embDel e (restrictDel e F)) = k - 1
      rw [embDel_restrictDel]; omega
    · left
      have hFeq : embDel e (restrictDel e F) = F := by
        rw [embDel_restrictDel, Finset.erase_eq_of_notMem heF]
      refine ⟨restrictDel e F, ⟨((coloop_flat_iff M hcol _).1).mpr (hFeq.symm ▸ hF), ?_⟩, hFeq⟩
      change M.rk (embDel e (restrictDel e F)) = k
      rw [hFeq, hrF]
  · rintro (⟨G, ⟨hG, hrG⟩, rfl⟩ | ⟨G, ⟨hG, hrG⟩, rfl⟩)
    · exact ⟨((coloop_flat_iff M hcol G).1).mp hG, hrG⟩
    · refine ⟨((coloop_flat_iff M hcol G).2).mp hG, ?_⟩
      rw [coloop_rk_insert M hcol (notMem_embDel e G)]
      change (del M e).rk G + 1 = k; omega

/-- If `M` is simple of rank 4 with a coloop `e`, then `γ₂(M) = 0`. -/
lemma simple_rank4_gamma2_of_coloop (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    {e : α} (hcol : M.rk (Finset.univ.erase e) + 1 = M.rank) :
    M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 = 0 := by
  rw [simple_rank4_gamma2_eq M hS hr]
  let M' := del M e
  have hS' : M'.IsSimple := del_isSimple M e hS
  have hr' : M'.rank = 3 := by rw [del_rank]; omega
  have hdisj : ∀ (S T : Finset (Finset {x : α // x ≠ e})),
      Disjoint (S.image (embDel e)) (T.image (fun G => insert e (embDel e G))) := by
    intro S T
    refine Finset.disjoint_left.mpr fun F h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨G₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨G₂, _, heq⟩
    exact (notMem_embDel e G₁) (heq ▸ Finset.mem_insert_self e _)
  have hinj1 : Function.Injective (embDel e) := fun A B h => by
    rw [← restrictDel_embDel e A, ← restrictDel_embDel e B, h]
  have hinj2 : Function.Injective (fun G : Finset {x : α // x ≠ e} => insert e (embDel e G)) := by
    intro A B h
    have her : (insert e (embDel e A)).erase e = (insert e (embDel e B)).erase e := congrArg (·.erase e) h
    rw [Finset.erase_insert (notMem_embDel e A), Finset.erase_insert (notMem_embDel e B)] at her
    exact hinj1 her
  have hH3 : M.flats.filter (fun H => M.rk H = 3) =
      (M'.flats.filter (fun G => M'.rk G = 3)).image (embDel e) ∪
      (M'.flats.filter (fun G => M'.rk G = 2)).image (fun G => insert e (embDel e G)) :=
    coloop_rank_split M hcol (by omega)
  have hL2 : M.flats.filter (fun L => M.rk L = 2) =
      (M'.flats.filter (fun G => M'.rk G = 2)).image (embDel e) ∪
      (M'.flats.filter (fun G => M'.rk G = 1)).image (fun G => insert e (embDel e G)) :=
    coloop_rank_split M hcol (by omega)
  have htop3 : M'.flats.filter (fun G => M'.rk G = 3) = {Finset.univ} := by
    ext G
    simp only [Finset.mem_filter, M'.mem_flats_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hG, hrG⟩ => M'.eq_of_subset_of_rk_eq hG (Finset.subset_univ G) (by rw [hrG]; exact hr'.symm),
      fun h => by subst h; exact ⟨M'.isFlat_univ, hr'⟩⟩
  rw [hH3, hL2, Finset.sum_union (hdisj _ _), Finset.sum_union (hdisj _ _),
    Finset.sum_image (fun _ _ _ _ h => hinj1 h), Finset.sum_image (fun _ _ _ _ h => hinj2 h),
    Finset.sum_image (fun _ _ _ _ h => hinj1 h), Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
  rw [htop3, Finset.sum_singleton, simple_rank1_flats M' hS',
    Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  have hmatch1 :
      ∑ G ∈ M'.flats.filter (fun G => M'.rk G = 2), (((insert e (embDel e G)).card : ℤ) - 2) =
        ∑ G ∈ M'.flats.filter (fun G => M'.rk G = 2), (((embDel e G).card : ℤ) - 1) := by
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.card_insert_of_notMem (notMem_embDel e G)]; push_cast; ring
  have hmatch2 :
      ∑ x : {x : α // x ≠ e}, (((insert e (embDel e {x})).card : ℤ) - 1) =
        ((embDel e (Finset.univ : Finset {x : α // x ≠ e})).card : ℤ) := by
    have h1 : ∀ x : {x : α // x ≠ e}, (((insert e (embDel e {x})).card : ℤ) - 1) = 1 := by
      intro x
      rw [Finset.card_insert_of_notMem (notMem_embDel e {x}), embDel_card, Finset.card_singleton]
      norm_num
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one, embDel_card]
  rw [hmatch1, hmatch2]
  ring

/-- If `M` is simple of rank 5 with a coloop `e`, and `M' := del M e` (simple of rank 4), then
`z₁(M) = z₁(M') + 1` and `z₂(M) = z₂(M') + z₁(M')` (hence `γ₂(M) = γ₂(M')` and `Δ₅(M) = Δ₄(M')`). -/
lemma simple_rank5_coloop_z1_z2 (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {e : α} (hcol : M.rk (Finset.univ.erase e) + 1 = M.rank) :
    M.zPoly.coeff 1 = (del M e).zPoly.coeff 1 + 1 ∧
    M.zPoly.coeff 2 = (del M e).zPoly.coeff 2 + (del M e).zPoly.coeff 1 := by
  let M' := del M e
  have hS' : M'.IsSimple := del_isSimple M e hS
  have hr' : M'.rank = 4 := by rw [del_rank]; omega
  have hdisj : ∀ (S T : Finset (Finset {x : α // x ≠ e})),
      Disjoint (S.image (embDel e)) (T.image (fun G => insert e (embDel e G))) := by
    intro S T
    refine Finset.disjoint_left.mpr fun F h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨G₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨G₂, _, heq⟩
    exact (notMem_embDel e G₁) (heq ▸ Finset.mem_insert_self e _)
  have hinj1 : Function.Injective (embDel e) := fun A B h => by
    rw [← restrictDel_embDel e A, ← restrictDel_embDel e B, h]
  have hinj2 : Function.Injective (fun G : Finset {x : α // x ≠ e} => insert e (embDel e G)) := by
    intro A B h
    have her : (insert e (embDel e A)).erase e = (insert e (embDel e B)).erase e := congrArg (·.erase e) h
    rw [Finset.erase_insert (notMem_embDel e A), Finset.erase_insert (notMem_embDel e B)] at her
    exact hinj1 her
  have htop4 : M'.flats.filter (fun G => M'.rk G = 4) = {Finset.univ} := by
    ext G
    simp only [Finset.mem_filter, M'.mem_flats_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hG, hrG⟩ => M'.eq_of_subset_of_rk_eq hG (Finset.subset_univ G) (by rw [hrG]; exact hr'.symm),
      fun h => by subst h; exact ⟨M'.isFlat_univ, hr'⟩⟩
  have hz1 : M.zPoly.coeff 1 = M'.zPoly.coeff 1 + 1 := by
    rw [M.zPoly_coeff_one (by omega), M'.zPoly_coeff_one (by omega), hr, hr']
    simp only [Nat.reduceSub, simple_slice_eq_filter M hS, simple_slice_eq_filter M' hS']
    rw [coloop_rank_split M hcol (by omega : 1 ≤ 4), Finset.card_union_of_disjoint (hdisj _ _),
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      htop4, Finset.card_singleton]
    push_cast; ring
  have hz2 : M.zPoly.coeff 2 = M'.zPoly.coeff 2 + M'.zPoly.coeff 1 := by
    rw [M.zPoly_coeff_two (by omega), M'.zPoly_coeff_two (by omega), M'.zPoly_coeff_one (by omega), hr, hr']
    simp only [Nat.reduceSub, simple_slice_eq_filter M hS, simple_slice_eq_filter M' hS']
    rw [coloop_rank_split M hcol (by omega : 1 ≤ 3), Finset.card_union_of_disjoint (hdisj _ _),
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
    rw [coloop_rank_split M hcol (by omega : 1 ≤ 2), Finset.sum_union (hdisj _ _),
      Finset.sum_image (fun _ _ _ _ h => hinj1 h), Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
    -- First sum: for L' ∈ L₂(M'), d₄(embDel L') = 1 + d₃^{M'}(L') = d₃(embDel L'), so diff = 0!
    have hsum_emb :
        ∑ L' ∈ M'.flats.filter (fun G => M'.rk G = 2),
          (((M.slice (embDel e L') Finset.univ 2).card : ℤ) -
           ((M.slice (embDel e L') Finset.univ 1).card : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun L' hL' => ?_
      have hl' := Finset.mem_filter.mp hL'
      have h4_eq : M.slice (embDel e L') Finset.univ 2 =
          insert (embDel e Finset.univ)
            ((M'.flats.filter (fun H' => M'.rk H' = 3 ∧ L' ⊆ H')).image (fun H' => insert e (embDel e H'))) := by
        ext H
        simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, Finset.mem_insert,
          Finset.mem_image, M'.mem_flats_iff]
        have hrL : M.rk (embDel e L') = 2 := hl'.2
        rw [hrL]
        constructor
        · rintro ⟨hH, hrH, hsub⟩
          have hmem : H ∈ M.flats.filter (fun F => M.rk F = 4) := Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hH, hrH⟩
          rw [coloop_rank_split M hcol (by omega : 1 ≤ 4), htop4, Finset.image_singleton] at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact Or.inl (Finset.mem_singleton.mp h1)
          · right
            rcases Finset.mem_image.mp h2 with ⟨H', hH', rfl⟩
            have hh' := Finset.mem_filter.mp hH'
            refine ⟨H', ⟨(M'.mem_flats_iff).mp hh'.1, hh'.2, ?_⟩, rfl⟩
            rw [← embDel_subset_iff e]
            intro y hy
            rcases Finset.mem_insert.mp (hsub hy) with hye | hyH
            · exact ((notMem_embDel e L') (hye ▸ hy)).elim
            · exact hyH
        · rintro (rfl | ⟨H', ⟨hH', hrH', hL'H'⟩, rfl⟩)
          · exact ⟨((coloop_flat_iff M hcol Finset.univ).1).mp M'.isFlat_univ, hr',
              (embDel_subset_iff e _ _).mpr (Finset.subset_univ _)⟩
          · exact ⟨((coloop_flat_iff M hcol H').2).mp hH',
              by rw [coloop_rk_insert M hcol (notMem_embDel e H')]; change M'.rk H' + 1 = 4; omega,
              ((embDel_subset_iff e _ _).mpr hL'H').trans (Finset.subset_insert e _)⟩
      have h3_eq : M.slice (embDel e L') Finset.univ 1 =
          insert (insert e (embDel e L'))
            ((M'.flats.filter (fun H' => M'.rk H' = 3 ∧ L' ⊆ H')).image (embDel e)) := by
        ext P
        simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, Finset.mem_insert,
          Finset.mem_image, M'.mem_flats_iff]
        have hrL : M.rk (embDel e L') = 2 := hl'.2
        rw [hrL]
        constructor
        · rintro ⟨hP, hrP, hsub⟩
          have hmem : P ∈ M.flats.filter (fun F => M.rk F = 3) := Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hP, hrP⟩
          rw [coloop_rank_split M hcol (by omega : 1 ≤ 3)] at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · right
            rcases Finset.mem_image.mp h1 with ⟨H', hH', rfl⟩
            have hh' := Finset.mem_filter.mp hH'
            exact ⟨H', ⟨(M'.mem_flats_iff).mp hh'.1, hh'.2, (embDel_subset_iff e _ _).mp hsub⟩, rfl⟩
          · left
            rcases Finset.mem_image.mp h2 with ⟨L₂, hL₂, rfl⟩
            have hl2 := Finset.mem_filter.mp hL₂
            have hsub2 : L' ⊆ L₂ := by
              rw [← embDel_subset_iff e]
              intro y hy
              rcases Finset.mem_insert.mp (hsub hy) with hye | hy2
              · exact ((notMem_embDel e L') (hye ▸ hy)).elim
              · exact hy2
            have hrL' : M'.rk L' = 2 := hl'.2
            have hrL2 : M'.rk L₂ = 2 := hl2.2
            have heqL : L' = L₂ := M'.eq_of_subset_of_rk_eq ((M'.mem_flats_iff).mp hl'.1) hsub2 (by omega)
            rw [heqL]
        · rintro (rfl | ⟨H', ⟨hH', hrH', hL'H'⟩, rfl⟩)
          · exact ⟨((coloop_flat_iff M hcol L').2).mp ((M'.mem_flats_iff).mp hl'.1),
              by rw [coloop_rk_insert M hcol (notMem_embDel e L')]; change M'.rk L' + 1 = 3; omega,
              Finset.subset_insert e _⟩
          · exact ⟨((coloop_flat_iff M hcol H').1).mp hH', hrH', (embDel_subset_iff e _ _).mpr hL'H'⟩
      have hnot1 : embDel e Finset.univ ∉
          (M'.flats.filter (fun H' => M'.rk H' = 3 ∧ L' ⊆ H')).image (fun H' => insert e (embDel e H')) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨H', _, heq⟩
        exact (notMem_embDel e Finset.univ) (heq ▸ Finset.mem_insert_self e _)
      have hnot2 : insert e (embDel e L') ∉
          (M'.flats.filter (fun H' => M'.rk H' = 3 ∧ L' ⊆ H')).image (embDel e) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨H', _, heq⟩
        exact (notMem_embDel e H') (heq.symm ▸ Finset.mem_insert_self e _)
      rw [h4_eq, h3_eq, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_image_of_injective _ hinj2, Finset.card_image_of_injective _ hinj1]
      ring
    -- Second sum: for P' ∈ L₁(M'), d₄(insert e (embDel P')) = d₃^{M'}(P'), d₃(...) = d₂^{M'}(P')!
    have hsum_ins :
        ∑ P' ∈ M'.flats.filter (fun G => M'.rk G = 1),
          (((M.slice (insert e (embDel e P')) Finset.univ 2).card : ℤ) -
           ((M.slice (insert e (embDel e P')) Finset.univ 1).card : ℤ)) =
        ∑ P' ∈ M'.flats.filter (fun G => M'.rk G = 1),
          (((M'.slice P' Finset.univ 2).card : ℤ) - ((M'.slice P' Finset.univ 1).card : ℤ)) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      have hp' := Finset.mem_filter.mp hP'
      have h4_eq : M.slice (insert e (embDel e P')) Finset.univ 2 =
          (M'.slice P' Finset.univ 2).image (fun H' => insert e (embDel e H')) := by
        ext H
        simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, Finset.mem_image,
          M'.mem_flats_iff]
        have hrP : M.rk (insert e (embDel e P')) = 2 := by
          rw [coloop_rk_insert M hcol (notMem_embDel e P')]; change M'.rk P' + 1 = 2; omega
        rw [hrP, hp'.2]
        constructor
        · rintro ⟨hH, hrH, hsub⟩
          have hmem : H ∈ M.flats.filter (fun F => M.rk F = 4) := Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hH, hrH⟩
          rw [coloop_rank_split M hcol (by omega : 1 ≤ 4), htop4, Finset.image_singleton] at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exfalso
            have heH : e ∈ embDel e Finset.univ := (Finset.mem_singleton.mp h1) ▸ hsub (Finset.mem_insert_self e _)
            exact notMem_embDel e Finset.univ heH
          · rcases Finset.mem_image.mp h2 with ⟨H', hH', rfl⟩
            have hh' := Finset.mem_filter.mp hH'
            refine ⟨H', ⟨(M'.mem_flats_iff).mp hh'.1, hh'.2, ?_⟩, rfl⟩
            rw [← embDel_subset_iff e]
            intro y hy
            rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hy)) with hye | hyH
            · exact ((notMem_embDel e P') (hye ▸ hy)).elim
            · exact hyH
        · rintro ⟨H', ⟨hH', hrH', hP'H'⟩, rfl⟩
          exact ⟨((coloop_flat_iff M hcol H').2).mp hH',
            by rw [coloop_rk_insert M hcol (notMem_embDel e H')]; change M'.rk H' + 1 = 4; omega,
            Finset.insert_subset_insert e ((embDel_subset_iff e _ _).mpr hP'H')⟩
      have h3_eq : M.slice (insert e (embDel e P')) Finset.univ 1 =
          (M'.slice P' Finset.univ 1).image (fun L' => insert e (embDel e L')) := by
        ext Q
        simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, Finset.mem_image,
          M'.mem_flats_iff]
        have hrP : M.rk (insert e (embDel e P')) = 2 := by
          rw [coloop_rk_insert M hcol (notMem_embDel e P')]; change M'.rk P' + 1 = 2; omega
        rw [hrP, hp'.2]
        constructor
        · rintro ⟨hQ, hrQ, hsub⟩
          have hmem : Q ∈ M.flats.filter (fun F => M.rk F = 3) := Finset.mem_filter.mpr ⟨(M.mem_flats_iff).mpr hQ, hrQ⟩
          rw [coloop_rank_split M hcol (by omega : 1 ≤ 3)] at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exfalso
            rcases Finset.mem_image.mp h1 with ⟨H', _, rfl⟩
            exact notMem_embDel e H' (hsub (Finset.mem_insert_self e _))
          · rcases Finset.mem_image.mp h2 with ⟨L', hL', rfl⟩
            have hl' := Finset.mem_filter.mp hL'
            refine ⟨L', ⟨(M'.mem_flats_iff).mp hl'.1, hl'.2, ?_⟩, rfl⟩
            rw [← embDel_subset_iff e]
            intro y hy
            rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hy)) with hye | hyL
            · exact ((notMem_embDel e P') (hye ▸ hy)).elim
            · exact hyL
        · rintro ⟨L', ⟨hL', hrL', hP'L'⟩, rfl⟩
          exact ⟨((coloop_flat_iff M hcol L').2).mp hL',
            by rw [coloop_rk_insert M hcol (notMem_embDel e L')]; change M'.rk L' + 1 = 3; omega,
            Finset.insert_subset_insert e ((embDel_subset_iff e _ _).mpr hP'L')⟩
      rw [h4_eq, h3_eq, Finset.card_image_of_injective _ hinj2, Finset.card_image_of_injective _ hinj2]
    rw [hsum_emb, zero_add, hsum_ins]
    push_cast; ring
  exact ⟨hz1, hz2⟩

/-! ### 4. Exact Single-Point Deletion Identities & Induction for `γ₂ ≥ 0` (Ranks 4 & 5) -/

/-- **Rank-4 Single-Point Deletion Identity:** For any simple rank-4 matroid `M` and non-coloop `e`,
`γ₂(M) ≥ γ₂(M \ e)`. -/
lemma simple_rank4_gamma2_del_ge (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4)
    {e : α} (hnc : M.rk (Finset.univ.erase e) = 4) :
    (del M e).zPoly.coeff 2 - 2 * (del M e).zPoly.coeff 1 + 2 ≤
      M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 := by
  let M' := del M e
  have hS' : M'.IsSimple := del_isSimple M e hS
  have hr' : M'.rank = 4 := by rw [del_rank]; exact hnc
  rw [simple_rank4_gamma2_eq M hS hr, simple_rank4_gamma2_eq M' hS' hr']
  -- Partition H ∈ L₃(M) into surviving (rk(H.erase e) = 3) and collapsing (rk(H.erase e) = 2),
  -- and L ∈ L₂(M) into surviving (rk(L.erase e) = 2) and collapsing (rk(L.erase e) = 1).
  have hH_part :
      ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), ((H.card : ℤ) - 2) =
        (∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) = 3), ((H.card : ℤ) - 2)) +
        (∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) ≠ 3), ((H.card : ℤ) - 2)) := by
    rw [← Finset.sum_union]
    · congr 1; ext H; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · exact Finset.disjoint_left.mpr fun H h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hL_part :
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((L.card : ℤ) - 1) =
        (∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) = 2), ((L.card : ℤ) - 1)) +
        (∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) ≠ 2), ((L.card : ℤ) - 1)) := by
    rw [← Finset.sum_union]
    · congr 1; ext L; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · exact Finset.disjoint_left.mpr fun L h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  -- Biject surviving rank-k flats with rank-k flats of M' via restrictDel e.
  have hH_surv :
      ∑ H' ∈ M'.flats.filter (fun H' => M'.rk H' = 3), ((H'.card : ℤ) - 2) =
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) = 3),
          (((H.erase e).card : ℤ) - 2) := by
    symm
    refine Finset.sum_bij (fun H _ => restrictDel e H) ?_ ?_ ?_ ?_
    · intro H hH
      rw [Finset.mem_filter, M.mem_flats_iff] at hH
      rw [Finset.mem_filter, M'.mem_flats_iff]
      exact ⟨del_isFlat_restrict M e hH.1 (by omega),
        by change M.rk (embDel e (restrictDel e H)) = 3; rw [embDel_restrictDel, hH.2.2]⟩
    · intro H₁ hH₁ H₂ hH₂ heq
      rw [Finset.mem_filter, M.mem_flats_iff] at hH₁ hH₂
      have her : H₁.erase e = H₂.erase e := by
        rw [← embDel_restrictDel e H₁, ← embDel_restrictDel e H₂, heq]
      have c1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hH₁.1 (Finset.erase_subset e H₁))
        (by rw [M.rk_cl, hH₁.2.2, hH₁.2.1])
      have c2 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hH₂.1 (Finset.erase_subset e H₂))
        (by rw [M.rk_cl, hH₂.2.2, hH₂.2.1])
      rw [← c1, ← c2, her]
    · intro H' hH'
      rw [Finset.mem_filter, M'.mem_flats_iff] at hH'
      refine ⟨M.cl (embDel e H'), ?_, cl_embDel_restrict M e hH'.1⟩
      rw [Finset.mem_filter, M.mem_flats_iff]
      refine ⟨M.isFlat_cl _, by rw [M.rk_cl]; exact hH'.2, ?_⟩
      rw [← embDel_restrictDel e (M.cl (embDel e H')), cl_embDel_restrict M e hH'.1]
      exact hH'.2
    · intro H _
      rw [← embDel_card e (restrictDel e H), embDel_restrictDel]
  have hL_surv :
      ∑ L' ∈ M'.flats.filter (fun L' => M'.rk L' = 2), ((L'.card : ℤ) - 1) =
        ∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) = 2),
          (((L.erase e).card : ℤ) - 1) := by
    symm
    refine Finset.sum_bij (fun L _ => restrictDel e L) ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_filter, M.mem_flats_iff] at hL
      rw [Finset.mem_filter, M'.mem_flats_iff]
      exact ⟨del_isFlat_restrict M e hL.1 (by omega),
        by change M.rk (embDel e (restrictDel e L)) = 2; rw [embDel_restrictDel, hL.2.2]⟩
    · intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_filter, M.mem_flats_iff] at hL₁ hL₂
      have her : L₁.erase e = L₂.erase e := by
        rw [← embDel_restrictDel e L₁, ← embDel_restrictDel e L₂, heq]
      have c1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hL₁.1 (Finset.erase_subset e L₁))
        (by rw [M.rk_cl, hL₁.2.2, hL₁.2.1])
      have c2 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hL₂.1 (Finset.erase_subset e L₂))
        (by rw [M.rk_cl, hL₂.2.2, hL₂.2.1])
      rw [← c1, ← c2, her]
    · intro L' hL'
      rw [Finset.mem_filter, M'.mem_flats_iff] at hL'
      refine ⟨M.cl (embDel e L'), ?_, cl_embDel_restrict M e hL'.1⟩
      rw [Finset.mem_filter, M.mem_flats_iff]
      refine ⟨M.isFlat_cl _, by rw [M.rk_cl]; exact hL'.2, ?_⟩
      rw [← embDel_restrictDel e (M.cl (embDel e L')), cl_embDel_restrict M e hL'.1]
      exact hL'.2
    · intro L _
      rw [← embDel_card e (restrictDel e L), embDel_restrictDel]
  -- Drop on H's ≥ d₃(e), drop on L's = d₂(e), and d₃(e) ≥ d₂(e) by rank3_points_le_lines!
  have hH_drop :
      ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), (if e ∈ H then (1 : ℤ) else 0) ≤
        (∑ H ∈ M.flats.filter (fun H => M.rk H = 3), ((H.card : ℤ) - 2)) -
        (∑ H' ∈ M'.flats.filter (fun H' => M'.rk H' = 3), ((H'.card : ℤ) - 2)) := by
    rw [hH_part, hH_surv]
    have hsplit_e :
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), (if e ∈ H then (1 : ℤ) else 0) =
          (∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) = 3), (if e ∈ H then (1 : ℤ) else 0)) +
          (∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) ≠ 3), (if e ∈ H then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_union]
      · congr 1; ext H; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · exact Finset.disjoint_left.mpr fun H h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hsplit_e]
    have h1 :
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) = 3), (if e ∈ H then (1 : ℤ) else 0) =
          (∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) = 3), ((H.card : ℤ) - 2)) -
          (∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) = 3), (((H.erase e).card : ℤ) - 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases heH : e ∈ H
      · have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨e, heH⟩
        simp only [heH, ↓reduceIte, Finset.card_erase_of_mem heH]
        omega
      · simp [heH]
    have h2 :
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) ≠ 3), (if e ∈ H then (1 : ℤ) else 0) ≤
          ∑ H ∈ M.flats.filter (fun H => M.rk H = 3 ∧ M.rk (H.erase e) ≠ 3), ((H.card : ℤ) - 2) := by
      refine Finset.sum_le_sum fun H hH => ?_
      have hrH : M.rk H = 3 := (Finset.mem_filter.mp hH).2.1
      have hge3 : 3 ≤ H.card := by have := M.rk_le_card H; omega
      split_ifs <;> omega
    linarith
  have hL_drop :
      (∑ L ∈ M.flats.filter (fun L => M.rk L = 2), ((L.card : ℤ) - 1)) -
      (∑ L' ∈ M'.flats.filter (fun L' => M'.rk L' = 2), ((L'.card : ℤ) - 1)) =
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (if e ∈ L then (1 : ℤ) else 0) := by
    rw [hL_part, hL_surv]
    have hsplit_e :
        ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (if e ∈ L then (1 : ℤ) else 0) =
          (∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) = 2), (if e ∈ L then (1 : ℤ) else 0)) +
          (∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) ≠ 2), (if e ∈ L then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_union]
      · congr 1; ext L; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · exact Finset.disjoint_left.mpr fun L h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hsplit_e]
    have h1 :
        (∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) = 2), ((L.card : ℤ) - 1)) -
        (∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) = 2), (((L.erase e).card : ℤ) - 1)) =
          ∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) = 2), (if e ∈ L then (1 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ => ?_
      by_cases heL : e ∈ L
      · have hpos : 1 ≤ L.card := Finset.card_pos.mpr ⟨e, heL⟩
        simp only [heL, ↓reduceIte, Finset.card_erase_of_mem heL]
        omega
      · simp [heL]
    have h2 :
        ∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) ≠ 2), ((L.card : ℤ) - 1) =
          ∑ L ∈ M.flats.filter (fun L => M.rk L = 2 ∧ M.rk (L.erase e) ≠ 2), (if e ∈ L then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun L hL => ?_
      have hl := Finset.mem_filter.mp hL
      have heL : e ∈ L := by
        by_contra hnot; rw [Finset.erase_eq_of_notMem hnot] at hl; exact hl.2.2 hl.2.1
      have hcard2 : L.card = 2 := by
        have hge2 : 2 ≤ L.card := by have := M.rk_le_card L; omega
        by_contra hne2
        have her2 : 2 ≤ (L.erase e).card := by rw [Finset.card_erase_of_mem heL]; omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.erase e).card)
        have hsub : ({x, y} : Finset α) ⊆ L.erase e :=
          Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
        have h1' : 2 ≤ M.rk (L.erase e) := by
          have := M.rk_mono hsub
          rw [hS {x, y} (by rw [Finset.card_pair hxy]), Finset.card_pair hxy] at this; exact this
        have h2' : M.rk (L.erase e) ≤ 2 := hl.2.1 ▸ M.rk_mono (Finset.erase_subset e L)
        exact hl.2.2 (by omega)
      simp [heL, hcard2]
    linarith
  -- Finally, d₂(e) ≤ d₃(e) by rank3_points_le_lines on [{e}, univ]!
  have hfe : M.IsFlat ({e} : Finset α) := by
    have hmem : ({e} : Finset α) ∈ M.flats.filter (fun P => M.rk P = 1) := by
      rw [simple_rank1_flats M hS]; exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
    exact (M.mem_flats_iff).mp (Finset.mem_filter.mp hmem).1
  have hrke : M.rk ({e} : Finset α) = 1 := by rw [hS {e} (by simp), Finset.card_singleton]
  have hd_le := M.rank3_points_le_lines hfe (by omega)
  have hd2_eq :
      ∑ L ∈ M.flats.filter (fun L => M.rk L = 2), (if e ∈ L then (1 : ℤ) else 0) =
        ((M.slice ({e} : Finset α) Finset.univ 1).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset : (M.flats.filter (fun L => M.rk L = 2)).filter (fun L => e ∈ L) =
        M.slice ({e} : Finset α) Finset.univ 1 := by
      ext L
      simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, hrke, Finset.singleton_subset_iff]
      norm_num; tauto
    rw [hset]
  have hd3_eq :
      ∑ H ∈ M.flats.filter (fun H => M.rk H = 3), (if e ∈ H then (1 : ℤ) else 0) =
        ((M.slice ({e} : Finset α) Finset.univ 2).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset : (M.flats.filter (fun H => M.rk H = 3)).filter (fun H => e ∈ H) =
        M.slice ({e} : Finset α) Finset.univ 2 := by
      ext H
      simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, hrke, Finset.singleton_subset_iff]
      norm_num; tauto
    rw [hset]
  have hd_leZ : ((M.slice ({e} : Finset α) Finset.univ 1).card : ℤ) ≤
      ((M.slice ({e} : Finset α) Finset.univ 2).card : ℤ) := by exact_mod_cast hd_le
  linarith

/-- Elementary Rank-4 `γ₂ ≥ 0` for all simple rank-4 matroids by induction on `|α|`. -/
theorem simple_rank4_gamma2_nonneg :
    ∀ n : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (M : FinMatroid β),
      Fintype.card β = n → M.IsSimple → M.rank = 4 →
      0 ≤ M.zPoly.coeff 2 - 2 * M.zPoly.coeff 1 + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β _ _ M hcard hS hr
    have hpos : 0 < Fintype.card β := by
      have := M.rk_le_card Finset.univ; change M.rank ≤ Fintype.card β at this; omega
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp hpos
    by_cases hcol : M.rk (Finset.univ.erase e) + 1 = M.rank
    · rw [simple_rank4_gamma2_of_coloop M hS hr hcol]
    · have hle : M.rk (Finset.univ.erase e) ≤ M.rank := M.rk_mono (Finset.erase_subset e _)
      have hge : M.rank ≤ M.rk (Finset.univ.erase e) + 1 := by
        have := M.rk_insert_le_add_one (Finset.univ.erase e) e
        rwa [Finset.insert_erase (Finset.mem_univ e)] at this
      have hnc : M.rk (Finset.univ.erase e) = 4 := by omega
      have hstep := simple_rank4_gamma2_del_ge M hS hr hnc
      have hlt : Fintype.card {x : β // x ≠ e} < n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq e, hcard]; omega
      have hrec := ih _ hlt (del M e) rfl (del_isSimple M e hS) (by rw [del_rank]; exact hnc)
      linarith

/-- **Proposition 3.1 (Eq. (1)):** Exact single-point deletion monotonicity for simple rank-5 `γ₂`. -/
lemma simple_rank5_gamma2_del_ge (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 5)
    {e : α} (hnc : M.rk (Finset.univ.erase e) = 5) :
    (del M e).zPoly.coeff 2 - 3 * (del M e).zPoly.coeff 1 + 5 ≤
      M.zPoly.coeff 2 - 3 * M.zPoly.coeff 1 + 5 := by
  let M' := del M e
  have hS' : M'.IsSimple := del_isSimple M e hS
  have hr' : M'.rank = 5 := by rw [del_rank]; exact hnc
  rw [simple_rank5_gamma2_eq M hS hr, simple_rank5_gamma2_eq M' hS' hr']
  -- Partition H ∈ L₄(M) and P ∈ L₃(M) into surviving vs collapsing!
  have hH_surv :
      ∑ H' ∈ M'.flats.filter (fun H' => M'.rk H' = 4), ((linesIn M' H' : ℤ) - 3) =
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) = 4),
          ((linesIn M' (restrictDel e H) : ℤ) - 3) := by
    symm
    refine Finset.sum_bij (fun H _ => restrictDel e H) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro H hH
      rw [Finset.mem_filter, M.mem_flats_iff] at hH
      rw [Finset.mem_filter, M'.mem_flats_iff]
      exact ⟨del_isFlat_restrict M e hH.1 (by omega),
        by change M.rk (embDel e (restrictDel e H)) = 4; rw [embDel_restrictDel, hH.2.2]⟩
    · intro H₁ hH₁ H₂ hH₂ heq
      rw [Finset.mem_filter, M.mem_flats_iff] at hH₁ hH₂
      have her : H₁.erase e = H₂.erase e := by
        rw [← embDel_restrictDel e H₁, ← embDel_restrictDel e H₂, heq]
      have c1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hH₁.1 (Finset.erase_subset e H₁))
        (by rw [M.rk_cl, hH₁.2.2, hH₁.2.1])
      have c2 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hH₂.1 (Finset.erase_subset e H₂))
        (by rw [M.rk_cl, hH₂.2.2, hH₂.2.1])
      rw [← c1, ← c2, her]
    · intro H' hH'
      rw [Finset.mem_filter, M'.mem_flats_iff] at hH'
      refine ⟨M.cl (embDel e H'), ?_, cl_embDel_restrict M e hH'.1⟩
      rw [Finset.mem_filter, M.mem_flats_iff]
      refine ⟨M.isFlat_cl _, by rw [M.rk_cl]; exact hH'.2, ?_⟩
      rw [← embDel_restrictDel e (M.cl (embDel e H')), cl_embDel_restrict M e hH'.1]
      exact hH'.2
  have hP_surv :
      ∑ P' ∈ M'.flats.filter (fun P' => M'.rk P' = 3), ((linesIn M' P' : ℤ) - 1) =
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) = 3),
          ((linesIn M' (restrictDel e P) : ℤ) - 1) := by
    symm
    refine Finset.sum_bij (fun P _ => restrictDel e P) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro P hP
      rw [Finset.mem_filter, M.mem_flats_iff] at hP
      rw [Finset.mem_filter, M'.mem_flats_iff]
      exact ⟨del_isFlat_restrict M e hP.1 (by omega),
        by change M.rk (embDel e (restrictDel e P)) = 3; rw [embDel_restrictDel, hP.2.2]⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      rw [Finset.mem_filter, M.mem_flats_iff] at hP₁ hP₂
      have her : P₁.erase e = P₂.erase e := by
        rw [← embDel_restrictDel e P₁, ← embDel_restrictDel e P₂, heq]
      have c1 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hP₁.1 (Finset.erase_subset e P₁))
        (by rw [M.rk_cl, hP₁.2.2, hP₁.2.1])
      have c2 := M.eq_of_subset_of_rk_eq (M.isFlat_cl _) (M.cl_subset_of_isFlat hP₂.1 (Finset.erase_subset e P₂))
        (by rw [M.rk_cl, hP₂.2.2, hP₂.2.1])
      rw [← c1, ← c2, her]
    · intro P' hP'
      rw [Finset.mem_filter, M'.mem_flats_iff] at hP'
      refine ⟨M.cl (embDel e P'), ?_, cl_embDel_restrict M e hP'.1⟩
      rw [Finset.mem_filter, M.mem_flats_iff]
      refine ⟨M.isFlat_cl _, by rw [M.rk_cl]; exact hP'.2, ?_⟩
      rw [← embDel_restrictDel e (M.cl (embDel e P')), cl_embDel_restrict M e hP'.1]
      exact hP'.2
  -- Drop on H's ≥ ∑_{H ∈ L₄} twoLinesThruIn M e H (since W₂(H \ e) ≥ 3 for every collapsing H!).
  have hH_drop :
      ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (twoLinesThruIn M e H : ℤ) ≤
        (∑ H ∈ M.flats.filter (fun H => M.rk H = 4), ((linesIn M H : ℤ) - 3)) -
        (∑ H' ∈ M'.flats.filter (fun H' => M'.rk H' = 4), ((linesIn M' H' : ℤ) - 3)) := by
    have hpart : ∀ (f : Finset α → ℤ),
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), f H =
          (∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) = 4), f H) +
          (∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) ≠ 4), f H) := by
      intro f
      rw [← Finset.sum_union]
      · congr 1; ext H; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · exact Finset.disjoint_left.mpr fun H h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hpart (fun H => (twoLinesThruIn M e H : ℤ)), hpart (fun H => (linesIn M H : ℤ) - 3), hH_surv]
    have h1 :
        (∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) = 4), ((linesIn M H : ℤ) - 3)) -
        (∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) = 4), ((linesIn M' (restrictDel e H) : ℤ) - 3)) =
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) = 4), (twoLinesThruIn M e H : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun H hH => ?_
      have hh := Finset.mem_filter.mp hH
      have hsurv := surviving_lines_in_flat M e hS ((M.mem_flats_iff).mp hh.1) (by omega)
      have hsurv_z : (linesIn M' (restrictDel e H) : ℤ) + (twoLinesThruIn M e H : ℤ) = (linesIn M H : ℤ) := by
        exact_mod_cast hsurv
      omega
    have h2 :
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) ≠ 4), (twoLinesThruIn M e H : ℤ) ≤
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4 ∧ M.rk (H.erase e) ≠ 4), ((linesIn M H : ℤ) - 3) := by
      refine Finset.sum_le_sum fun H hH => ?_
      have hh := Finset.mem_filter.mp hH
      have hHflat : M.IsFlat H := (M.mem_flats_iff).mp hh.1
      have heH : e ∈ H := by
        by_contra hnot; rw [Finset.erase_eq_of_notMem hnot] at hh; exact hh.2.2 hh.2.1
      have hcoll : M.rk (H.erase e) + 1 = M.rk H := by
        have hle := M.rk_mono (Finset.erase_subset e H)
        have hge := M.rk_insert_le_add_one (H.erase e) e
        rw [Finset.insert_erase heH] at hge
        omega
      obtain ⟨hFer_flat, _, hsplit⟩ := collapsing_flat_lines M e hS hHflat heH hcoll
      have h3lines : 3 ≤ linesIn M (H.erase e) := by
        have hr3 : M.rk (H.erase e) = 3 := by omega
        obtain ⟨L₀, hL₀⟩ := M.exists_mem_slice (M.isFlat_empty_of_isSimple hS) hFer_flat
          (Finset.empty_subset _) 2 (by rw [hr3, M.rk_empty]; omega)
        have hl0 := (M.mem_slice_iff).mp hL₀
        have hrL₀ : M.rk L₀ = 2 := by rw [hl0.2.2.2, M.rk_empty]
        have hL₀ne : L₀ ≠ H.erase e := fun h => by rw [h] at hrL₀; omega
        obtain ⟨z, hzP, hzL₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hl0.2.2.1, hL₀ne⟩)
        have hL₀ge2 : 2 ≤ L₀.card := by have := M.rk_le_card L₀; omega
        obtain ⟨x, hxL₀, y, hyL₀, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < L₀.card)
        let L₁ := M.cl ({x, z} : Finset α)
        let L₂ := M.cl ({y, z} : Finset α)
        have hxz : x ≠ z := fun h => hzL₀ (h ▸ hxL₀)
        have hyz : y ≠ z := fun h => hzL₀ (h ▸ hyL₀)
        have hL₁_in : L₁ ∈ M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ H.erase e) := by
          rw [Finset.mem_filter, M.mem_flats_iff]
          exact ⟨M.isFlat_cl _, by rw [M.rk_cl, hS {x, z} (by rw [Finset.card_pair hxz]), Finset.card_pair hxz],
            M.cl_subset_of_isFlat hFer_flat (Finset.insert_subset (hl0.2.2.1 hxL₀) (Finset.singleton_subset_iff.mpr hzP))⟩
        have hL₂_in : L₂ ∈ M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ H.erase e) := by
          rw [Finset.mem_filter, M.mem_flats_iff]
          exact ⟨M.isFlat_cl _, by rw [M.rk_cl, hS {y, z} (by rw [Finset.card_pair hyz]), Finset.card_pair hyz],
            M.cl_subset_of_isFlat hFer_flat (Finset.insert_subset (hl0.2.2.1 hyL₀) (Finset.singleton_subset_iff.mpr hzP))⟩
        have hL₀_in : L₀ ∈ M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ H.erase e) := by
          rw [Finset.mem_filter, M.mem_flats_iff]; exact ⟨hl0.1, hrL₀, hl0.2.2.1⟩
        have hne01 : L₀ ≠ L₁ := fun h => hzL₀ (h ▸ M.subset_cl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
        have hne02 : L₀ ≠ L₂ := fun h => hzL₀ (h ▸ M.subset_cl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
        have hne12 : L₁ ≠ L₂ := by
          intro h
          have hxy_sub : ({x, y} : Finset α) ⊆ L₁ :=
            Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x {z}))
              (Finset.singleton_subset_iff.mpr (h ▸ M.subset_cl _ (Finset.mem_insert_self y {z})))
          have hL₀_eq : M.cl ({x, y} : Finset α) = L₀ :=
            M.eq_of_subset_of_rk_eq (M.isFlat_cl _)
              (M.cl_subset_of_isFlat hl0.1 (Finset.insert_subset hxL₀ (Finset.singleton_subset_iff.mpr hyL₀)))
              (by rw [M.rk_cl, hS {x, y} (by rw [Finset.card_pair hxy]), Finset.card_pair hxy, hrL₀])
          have hL₀L₁ : L₀ ⊆ L₁ := hL₀_eq ▸ M.cl_subset_of_isFlat (M.isFlat_cl _) hxy_sub
          exact hne01 (M.eq_of_subset_of_rk_eq hl0.1 hL₀L₁
            (by rw [hrL₀, M.rk_cl, hS {x, z} (by rw [Finset.card_pair hxz]), Finset.card_pair hxz]))
        have hsub3 : ({L₀, L₁, L₂} : Finset (Finset α)) ⊆
            M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ H.erase e) := by
          intro L hL
          rcases Finset.mem_insert.mp hL with rfl | hL
          · exact hL₀_in
          · rcases Finset.mem_insert.mp hL with rfl | hL
            · exact hL₁_in
            · rwa [Finset.mem_singleton.mp hL]
        have hc3 : ({L₀, L₁, L₂} : Finset (Finset α)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
        unfold linesIn
        exact hc3 ▸ Finset.card_le_card hsub3
      omega
    linarith
  -- Drop on P's = ∑_{P ∈ L₃} twoLinesThruIn M e P (since collapsing P has P \ e a line, W₂(P \ e) = 1!).
  have hP_drop :
      (∑ P ∈ M.flats.filter (fun P => M.rk P = 3), ((linesIn M P : ℤ) - 1)) -
      (∑ P' ∈ M'.flats.filter (fun P' => M'.rk P' = 3), ((linesIn M' P' : ℤ) - 1)) =
      ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (twoLinesThruIn M e P : ℤ) := by
    have hpart : ∀ (f : Finset α → ℤ),
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), f P =
          (∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) = 3), f P) +
          (∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) ≠ 3), f P) := by
      intro f
      rw [← Finset.sum_union]
      · congr 1; ext P; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · exact Finset.disjoint_left.mpr fun P h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hpart (fun P => (linesIn M P : ℤ) - 1), hpart (fun P => (twoLinesThruIn M e P : ℤ)), hP_surv]
    have h1 :
        (∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) = 3), ((linesIn M P : ℤ) - 1)) -
        (∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) = 3), ((linesIn M' (restrictDel e P) : ℤ) - 1)) =
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) = 3), (twoLinesThruIn M e P : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hp := Finset.mem_filter.mp hP
      have hsurv := surviving_lines_in_flat M e hS ((M.mem_flats_iff).mp hp.1) (by omega)
      have hsurv_z : (linesIn M' (restrictDel e P) : ℤ) + (twoLinesThruIn M e P : ℤ) = (linesIn M P : ℤ) := by
        exact_mod_cast hsurv
      omega
    have h2 :
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) ≠ 3), ((linesIn M P : ℤ) - 1) =
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3 ∧ M.rk (P.erase e) ≠ 3), (twoLinesThruIn M e P : ℤ) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hp := Finset.mem_filter.mp hP
      have hPflat : M.IsFlat P := (M.mem_flats_iff).mp hp.1
      have heP : e ∈ P := by
        by_contra hnot; rw [Finset.erase_eq_of_notMem hnot] at hp; exact hp.2.2 hp.2.1
      have hcoll : M.rk (P.erase e) + 1 = M.rk P := by
        have hle := M.rk_mono (Finset.erase_subset e P)
        have hge := M.rk_insert_le_add_one (P.erase e) e
        rw [Finset.insert_erase heP] at hge
        omega
      obtain ⟨hPer_flat, _, hsplit⟩ := collapsing_flat_lines M e hS hPflat heP hcoll
      have h1line : linesIn M (P.erase e) = 1 := by
        unfold linesIn
        have heq : M.flats.filter (fun L => M.rk L = 2 ∧ L ⊆ P.erase e) = {P.erase e} := by
          ext L
          simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_singleton]
          exact ⟨fun ⟨hL, hrL, hsub⟩ => M.eq_of_subset_of_rk_eq hL hsub (by omega),
            fun h => by subst h; exact ⟨hPer_flat, by omega, Finset.Subset.rfl⟩⟩
        rw [heq, Finset.card_singleton]
      omega
    linarith
  -- Double-count ∑ twoLinesThruIn across H ∈ L₄ vs P ∈ L₃: each 2-line L ∋ e has d₃(L) ≤ d₄(L)!
  have h2sum_le :
      ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (twoLinesThruIn M e P : ℤ) ≤
      ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (twoLinesThruIn M e H : ℤ) := by
    let T2 := M.flats.filter (fun L => M.rk L = 2 ∧ e ∈ L ∧ L.card = 2)
    have hL3_swap :
        ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (twoLinesThruIn M e P : ℤ) =
          ∑ L ∈ T2, ((M.slice L Finset.univ 1).card : ℤ) := by
      calc ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (twoLinesThruIn M e P : ℤ)
            = ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), ∑ L ∈ T2, (if L ⊆ P then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun P _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hset : T2.filter (fun L => L ⊆ P) =
                  M.flats.filter (fun L => M.rk L = 2 ∧ e ∈ L ∧ L.card = 2 ∧ L ⊆ P) := by
                ext L; simp only [T2, Finset.mem_filter]; tauto
              rw [hset]; rfl
          _ = ∑ L ∈ T2, ∑ P ∈ M.flats.filter (fun P => M.rk P = 3), (if L ⊆ P then (1 : ℤ) else 0) :=
              Finset.sum_comm
          _ = ∑ L ∈ T2, ((M.slice L Finset.univ 1).card : ℤ) := by
              refine Finset.sum_congr rfl fun L hL => ?_
              have hrL : M.rk L = 2 := (Finset.mem_filter.mp hL).2.1
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hset : (M.flats.filter (fun P => M.rk P = 3)).filter (fun P => L ⊆ P) =
                  M.slice L Finset.univ 1 := by
                ext P
                simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, hrL]
                norm_num; tauto
              rw [hset]
    have hL4_swap :
        ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (twoLinesThruIn M e H : ℤ) =
          ∑ L ∈ T2, ((M.slice L Finset.univ 2).card : ℤ) := by
      calc ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (twoLinesThruIn M e H : ℤ)
            = ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), ∑ L ∈ T2, (if L ⊆ H then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun H _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hset : T2.filter (fun L => L ⊆ H) =
                  M.flats.filter (fun L => M.rk L = 2 ∧ e ∈ L ∧ L.card = 2 ∧ L ⊆ H) := by
                ext L; simp only [T2, Finset.mem_filter]; tauto
              rw [hset]; rfl
          _ = ∑ L ∈ T2, ∑ H ∈ M.flats.filter (fun H => M.rk H = 4), (if L ⊆ H then (1 : ℤ) else 0) :=
              Finset.sum_comm
          _ = ∑ L ∈ T2, ((M.slice L Finset.univ 2).card : ℤ) := by
              refine Finset.sum_congr rfl fun L hL => ?_
              have hrL : M.rk L = 2 := (Finset.mem_filter.mp hL).2.1
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hset : (M.flats.filter (fun H => M.rk H = 4)).filter (fun H => L ⊆ H) =
                  M.slice L Finset.univ 2 := by
                ext H
                simp only [simple_slice_above_eq_filter, Finset.mem_filter, M.mem_flats_iff, hrL]
                norm_num; tauto
              rw [hset]
    rw [hL3_swap, hL4_swap]
    refine Finset.sum_le_sum fun L hL => ?_
    have hl := Finset.mem_filter.mp hL
    have hle := M.rank3_points_le_lines ((M.mem_flats_iff).mp hl.1) (by omega)
    exact_mod_cast hle
  linarith

/-- Elementary Rank-5 `γ₂ ≥ 0` for all simple rank-5 matroids by induction on `|α|`. -/
theorem simple_rank5_gamma2_nonneg :
    ∀ n : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (M : FinMatroid β),
      Fintype.card β = n → M.IsSimple → M.rank = 5 →
      0 ≤ M.zPoly.coeff 2 - 3 * M.zPoly.coeff 1 + 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β _ _ M hcard hS hr
    have hpos : 0 < Fintype.card β := by
      have := M.rk_le_card Finset.univ; change M.rank ≤ Fintype.card β at this; omega
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp hpos
    by_cases hcol : M.rk (Finset.univ.erase e) + 1 = M.rank
    · obtain ⟨hz1, hz2⟩ := simple_rank5_coloop_z1_z2 M hS hr hcol
      have h4 := simple_rank4_gamma2_nonneg (Fintype.card {x : β // x ≠ e}) (del M e) rfl
        (del_isSimple M e hS) (by rw [del_rank]; omega)
      linarith
    · have hle : M.rk (Finset.univ.erase e) ≤ M.rank := M.rk_mono (Finset.erase_subset e _)
      have hge : M.rank ≤ M.rk (Finset.univ.erase e) + 1 := by
        have := M.rk_insert_le_add_one (Finset.univ.erase e) e
        rwa [Finset.insert_erase (Finset.mem_univ e)] at this
      have hnc : M.rk (Finset.univ.erase e) = 5 := by omega
      have hstep := simple_rank5_gamma2_del_ge M hS hr hnc
      have hlt : Fintype.card {x : β // x ≠ e} < n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq e, hcard]; omega
      have hrec := ih _ hlt (del M e) rfl (del_isSimple M e hS) (by rw [del_rank]; exact hnc)
      linarith

end DeletionAndGamma

/-- **Proposition 3.1 (Elementary Rank-5 `γ`-Positivity):** For every finite matroid `M` of
rank `5`, `γ₂(M) = z₂(M) - 3 z₁(M) + 5 ≥ 0`. -/
theorem zPoly_rank5_gamma2_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 5 →
      0 ≤ M.zPoly.coeff 2 - 3 * M.zPoly.coeff 1 + 5 := by
  intro α _ _ M hr
  rw [← si_zPoly M]
  exact simple_rank5_gamma2_nonneg (Fintype.card (Atom M)) (si M) rfl (si_isSimple M)
    (by rw [si_rank, hr])

end ZmRank5RealRoots
