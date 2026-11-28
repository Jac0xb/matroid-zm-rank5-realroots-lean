module

public import ZmRank5RealRoots.Sec54Margin
public import ZmRank5RealRoots.Sec52Case2Crapo
public import ZmRank5RealRoots.Rank4Discriminant
public import Mathlib.Analysis.Real.Sqrt

/-!
# Real-Rootedness of Matroid `Z`-Polynomials in Rank `≤ 5` — Main Exports

Combines:
1. Disconnected simple rank-5 discriminant bound (`simple_rank5_disconnected_disc_nonneg`),
   combining coloop reduction (`simple_rank5_coloop_z1_z2` + `zPoly_rank4_disc_nonneg_proof`)
   with rank `3 + 2` separation (`simple_rank5_sep32_disc_nonneg`).
2. Full rank-5 discriminant theorem (`zPoly_rank5_disc_nonneg`) for arbitrary finite rank-5
   matroids via simplification (`si M`), uniting disconnected, two-plane (`Sec52Case2Crapo`),
   and connected non-two-plane (`Sec54Margin`, `Δ₅ ≥ 1`).
3. Elementary quadratic factorization (`quad_real_factor`) and complete palindromic splitting
   for ranks `0, 1, 2, 3, 4, 5` (`zPoly_realRooted_of_rank_le_five`).
4. Calibrations on `U_{5, 5}` (`γ₂ = 0, Δ₅ = 0`) and `U_{5, 7}` (simple, connected,
   non-two-plane, `Z = 1 + 35t + 140t² + 140t³ + 35t⁴ + t⁵`, `Δ₅ = 740`).
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

open ZmRank5RealRoots.FinMatroid

section MainHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Disconnected Simple Rank-5 Discriminant Bound -/

/-- For every disconnected simple rank-5 matroid `M`, `0 ≤ Δ₅(M) = z₁² + 2 z₁ + 5 - 4 z₂`.
Either `M` has a coloop `e` (so `Δ₅(M) = Δ₄(del M e) ≥ 0` by the rank-4 discriminant theorem),
or `M` admits a rank `3 + 2` separation (handled by `simple_rank5_sep32_disc_nonneg`). -/
private lemma simple_rank5_disconnected_disc_nonneg (M : FinMatroid α) (hS : M.IsSimple)
    (hr : M.rank = 5) (hdisc : ¬ M.IsConnected) :
    0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
  have hcol_case : ∀ e : α, M.rk (Finset.univ.erase e) = 4 →
      0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 := by
    intro e hce
    obtain ⟨hz1, hz2⟩ := simple_rank5_coloop_z1_z2 M hS hr (e := e) (by omega)
    have h4 := ((del M e).zPoly_rank4_disc_nonneg_proof (by rw [del_rank]; exact hce)).1
    nlinarith
  unfold FinMatroid.IsConnected at hdisc
  push Not at hdisc
  obtain ⟨A, hA1, hAc1, hlt⟩ := hdisc
  have hsubm := M.rk_submod A Aᶜ
  have hu : A ∪ Aᶜ = Finset.univ := by ext x; simp
  have hi : A ∩ Aᶜ = ∅ := by ext x; simp
  rw [hu, hi, M.rk_empty] at hsubm
  change M.rank + 0 ≤ M.rk A + M.rk Aᶜ at hsubm
  have hsep : M.rk A + M.rk Aᶜ = M.rank := by omega
  obtain ⟨hAflat, hAcflat, _⟩ := sep_flat_iff M hS hsep
  have hrA_pos : 1 ≤ M.rk A := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have h := M.rk_mono (Finset.singleton_subset_iff.mpr hx)
    rw [simple_rk_singleton M hS x] at h; exact h
  have hrAc_pos : 1 ≤ M.rk Aᶜ := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Aᶜ.card)
    have h := M.rk_mono (Finset.singleton_subset_iff.mpr hy)
    rw [simple_rk_singleton M hS y] at h; exact h
  have hcases : M.rk A = 1 ∨ M.rk A = 4 ∨ M.rk A = 3 ∨ M.rk A = 2 := by omega
  rcases hcases with hr1 | hr4 | hr3 | hr2
  · obtain ⟨e, hAe⟩ := (simple_rk_eq_one_iff M hS hAflat).mp hr1
    have hAc_eq : Aᶜ = Finset.univ.erase e := by
      ext x; simp only [Finset.mem_compl, hAe, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true]
    exact hcol_case e (by rw [← hAc_eq]; omega)
  · obtain ⟨e, hAce⟩ := (simple_rk_eq_one_iff M hS hAcflat).mp (by omega)
    have hA_eq : A = Finset.univ.erase e := by
      ext x
      have hx : x ∈ A ↔ x ∉ Aᶜ := by simp
      rw [hx, hAce]; simp
    exact hcol_case e (by rw [← hA_eq]; exact hr4)
  · exact simple_rank5_sep32_disc_nonneg M hS hr hr3 (by omega)
  · exact simple_rank5_sep32_disc_nonneg M hS hr (A := Aᶜ) (by omega) (by rw [compl_compl]; exact hr2)

/-! ### 2. Basis Lower Bound, Palindromic Expansions, and Quadratic Splitting -/

/-- Any finite matroid `M` contains a subset `B` of cardinality `k` and rank `k` for `k ≤ M.rank`. -/
private lemma exists_basis_card_eq (M : FinMatroid α) :
    ∀ k : ℕ, k ≤ M.rank → ∃ B : Finset α, B.card = k ∧ M.rk B = k := by
  intro k
  induction k with
  | zero =>
    intro _; exact ⟨∅, Finset.card_empty, M.rk_empty⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, hBc, hBr⟩ := ih (by omega)
    have hnot : ¬ (Finset.univ ⊆ M.cl B) := fun hsub => by
      have h := M.rk_mono hsub; rw [M.rk_cl, hBr] at h; change M.rank ≤ k at h; omega
    obtain ⟨x, _, hxcl⟩ := Finset.not_subset.mp hnot
    have hxB : x ∉ B := fun h => hxcl (M.subset_cl B h)
    have hlt : M.rk B < M.rk (insert x B) := by
      have hne := (M.mem_cl_iff).not.mp hxcl
      have hle := M.rk_mono (Finset.subset_insert x B)
      omega
    have hle1 := M.rk_insert_le_add_one B x
    exact ⟨insert x B, by rw [Finset.card_insert_of_notMem hxB, hBc], by omega⟩

/-- For any finite matroid `M` of rank `r ≥ 1`, `r ≤ (M.slice M.botFlat Finset.univ (r - 1)).card`. -/
private lemma rank_le_card_hyperplanes (M : FinMatroid α) (hr : 1 ≤ M.rank) :
    M.rank ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card := by
  obtain ⟨B, hBc, hBr⟩ := exists_basis_card_eq M M.rank le_rfl
  let f : α → Finset α := fun x => M.cl (B.erase x)
  have hf_rk : ∀ x ∈ B, M.rk (B.erase x) = M.rank - 1 := by
    intro x hx
    have h1 : M.rk (B.erase x) ≤ (B.erase x).card := M.rk_le_card _
    rw [Finset.card_erase_of_mem hx, hBc] at h1
    have h2 : M.rk (insert x (B.erase x)) ≤ M.rk (B.erase x) + 1 := M.rk_insert_le_add_one _ x
    rw [Finset.insert_erase hx, hBr] at h2
    omega
  have hf_mem : ∀ x ∈ B, f x ∈ M.slice M.botFlat Finset.univ (M.rank - 1) := by
    intro x hx
    refine (M.mem_slice_iff).mpr ⟨M.isFlat_cl _, M.botFlat_subset_of_isFlat (M.isFlat_cl _),
      Finset.subset_univ _, by rw [M.rk_cl, hf_rk x hx, M.rk_botFlat, zero_add]⟩
  have hf_notmem : ∀ x ∈ B, x ∉ f x := fun x hx hxcl => by
    have hsub : B ⊆ f x := by
      intro y hy; by_cases hyx : y = x
      · exact hyx ▸ hxcl
      · exact M.subset_cl _ (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    have h := M.rk_mono hsub; rw [hBr, M.rk_cl, hf_rk x hx] at h; omega
  have hf_inj : Set.InjOn f (B : Set α) := by
    intro x hx y hy heq
    by_contra hne
    have hx_in : x ∈ f y := M.subset_cl _ (Finset.mem_erase.mpr ⟨hne, hx⟩)
    exact hf_notmem x hx (heq ▸ hx_in)
  have hsub : B.image f ⊆ M.slice M.botFlat Finset.univ (M.rank - 1) := by
    intro H hH; rcases Finset.mem_image.mp hH with ⟨x, hx, rfl⟩; exact hf_mem x hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hf_inj, hBc] at hc
  exact hc

/-- Every monic palindromic quadratic `X² + b X + 1` with `b ≥ 2` factors over `ℝ` into two
linear factors with strictly negative real roots. -/
private lemma quad_real_factor (b : ℝ) (hb : 2 ≤ b) :
    ∃ r₁ r₂ : ℝ, r₁ < 0 ∧ r₂ < 0 ∧
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
        Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1 := by
  have hd : 0 ≤ b ^ 2 - 4 := by nlinarith
  set s : ℝ := Real.sqrt (b ^ 2 - 4)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = b ^ 2 - 4 := Real.sq_sqrt hd
  have hs_lt : s < b := by nlinarith
  refine ⟨(-b - s) / 2, (-b + s) / 2, by linarith, by linarith, ?_⟩
  have hsum : (-b - s) / 2 + (-b + s) / 2 = -b := by ring
  have hprod : ((-b - s) / 2) * ((-b + s) / 2) = 1 := by nlinarith
  have hexp :
      (Polynomial.X - Polynomial.C ((-b - s) / 2)) * (Polynomial.X - Polynomial.C ((-b + s) / 2)) =
        Polynomial.X ^ 2 - Polynomial.C ((-b - s) / 2 + (-b + s) / 2) * Polynomial.X +
          Polynomial.C (((-b - s) / 2) * ((-b + s) / 2)) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, hsum, hprod, map_neg, map_one]; ring

/-- Closed-form polynomial expansion of a rank-4 `Z`-polynomial. -/
private lemma zPoly_eq_of_rank4 (M : FinMatroid α) (hr : M.rank = 4) :
    M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X +
      Polynomial.C (M.zPoly.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (M.zPoly.coeff 1) * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  ext k
  have hc0 : M.zPoly.coeff 0 = 1 := M.zPoly_coeff_zero
  have hc3 : M.zPoly.coeff 3 = M.zPoly.coeff 1 := by
    have h := M.zPoly_coeff_symm (k := 1) (by omega); rwa [hr] at h
  have hc4 : M.zPoly.coeff 4 = 1 := by rw [← hr]; exact M.zPoly_coeff_top
  match k with
  | 0 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc0]
  | 1 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | 2 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | 3 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc3]
  | 4 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc4]
  | k + 5 =>
    rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show k + 5 ≠ 0 by omega, show 1 ≠ k + 5 by omega, show k + 5 ≠ 2 by omega,
      show k + 5 ≠ 3 by omega, show k + 5 ≠ 4 by omega, ↓reduceIte]
    ring

/-- Closed-form polynomial expansion of a rank-5 `Z`-polynomial. -/
private lemma zPoly_eq_of_rank5 (M : FinMatroid α) (hr : M.rank = 5) :
    M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X +
      Polynomial.C (M.zPoly.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (M.zPoly.coeff 2) * Polynomial.X ^ 3 +
      Polynomial.C (M.zPoly.coeff 1) * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
  ext k
  have hc0 : M.zPoly.coeff 0 = 1 := M.zPoly_coeff_zero
  have hc3 : M.zPoly.coeff 3 = M.zPoly.coeff 2 := by
    have h := M.zPoly_coeff_symm (k := 2) (by omega); rwa [hr] at h
  have hc4 : M.zPoly.coeff 4 = M.zPoly.coeff 1 := by
    have h := M.zPoly_coeff_symm (k := 1) (by omega); rwa [hr] at h
  have hc5 : M.zPoly.coeff 5 = 1 := by rw [← hr]; exact M.zPoly_coeff_top
  match k with
  | 0 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc0]
  | 1 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | 2 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  | 3 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc3]
  | 4 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc4]
  | 5 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp [hc5]
  | k + 6 =>
    rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show k + 6 ≠ 0 by omega, show 1 ≠ k + 6 by omega, show k + 6 ≠ 2 by omega,
      show k + 6 ≠ 3 by omega, show k + 6 ≠ 4 by omega, show k + 6 ≠ 5 by omega, ↓reduceIte]
    ring

/-- Number of `k`-element supersets of `L` inside `Finset.univ : Finset α`. -/
private lemma card_superset_powersetCard (L : Finset α) (k : ℕ) (hk : L.card ≤ k) :
    (Finset.univ.filter (fun F : Finset α => F.card = k ∧ L ⊆ F)).card =
      (Fintype.card α - L.card).choose (k - L.card) := by
  have heq : Finset.univ.filter (fun F : Finset α => F.card = k ∧ L ⊆ F) =
      (Lᶜ.powersetCard (k - L.card)).image (fun S => L ∪ S) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hFk, hLF⟩
      refine ⟨F \ L, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hLF⟩
      · intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · have hcard := Finset.card_union_of_disjoint (disjoint_sdiff_self_right : Disjoint L (F \ L))
        rw [Finset.union_sdiff_of_subset hLF, hFk] at hcard
        omega
    · rintro ⟨S, ⟨hSLc, hSc⟩, rfl⟩
      have hdisj : Disjoint L S := Finset.disjoint_left.mpr fun x hxL hxS =>
        (Finset.mem_compl.mp (hSLc hxS)) hxL
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hSc]; omega
  have hinj : Set.InjOn (fun S : Finset α => L ∪ S)
      (((Lᶜ.powersetCard (k - L.card) : Finset (Finset α)) : Set (Finset α))) := by
    intro S₁ h1 S₂ h2 hU
    dsimp only at hU
    have hd1 : Disjoint L S₁ := Finset.disjoint_left.mpr fun x hxL hxS =>
      (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp h1).1 hxS)) hxL
    have hd2 : Disjoint L S₂ := Finset.disjoint_left.mpr fun x hxL hxS =>
      (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp h2).1 hxS)) hxL
    have hdiff := congrArg (fun T => T \ L) hU
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using hdiff
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_compl]

end MainHelpers

/-! ### 3. Exported Theorems Matching `Challenge.lean` Verbatim -/

/-- **Main Discriminant Theorem (Rank `5`):** For every finite matroid `M` of rank `5`,
`Δ₅(M) = z₁(M)² + 2 z₁(M) + 5 - 4 z₂(M) ≥ 0`, with strict positivity `Δ₅(M) ≥ 1` whenever `M`
is connected and not a two-plane union. -/
theorem zPoly_rank5_disc_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 5 →
      0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 ∧
      (M.IsConnected → ¬ M.IsTwoPlaneUnion →
        1 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2) := by
  intro α _ _ M hr
  rw [← si_zPoly M]
  have hS : (si M).IsSimple := si_isSimple M
  have hr' : (si M).rank = 5 := by rw [si_rank, hr]
  refine ⟨?_, ?_⟩
  · by_cases hconn : (si M).IsConnected
    · by_cases htp : (si M).IsTwoPlaneUnion
      · exact simple_rank5_twoPlane_disc_nonneg (si M) hS hr' htp
      · linarith [simple_rank5_connected_nonTwoPlane_disc_pos (si M) hS hr' hconn htp]
    · exact simple_rank5_disconnected_disc_nonneg (si M) hS hr' hconn
  · intro hconn hntp
    exact simple_rank5_connected_nonTwoPlane_disc_pos (si M) hS hr'
      (si_isConnected M (by omega) hconn) (fun h => hntp ((si_isTwoPlaneUnion_iff M).mp h))

/-- **Main Theorem (Real-Rootedness of `Z_M(t)` in Rank `≤ 5`):** For every finite matroid `M`
of rank `r ≤ 5`, `Z_M(t)` splits completely over `ℝ` into `r` linear factors with strictly
negative real roots. -/
theorem zPoly_realRooted_of_rank_le_five :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 5 →
      ∃ roots : Fin M.rank → ℝ,
        (∀ i : Fin M.rank, roots i < 0) ∧
        M.zPoly.map (Int.castRingHom ℝ) =
          ∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i)) := by
  intro α _ _ M hr
  have hr_cases : M.rank = 0 ∨ M.rank = 1 ∨ M.rank = 2 ∨ M.rank = 3 ∨ M.rank = 4 ∨ M.rank = 5 := by
    omega
  rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5
  · -- Rank `0`: `Z_M(t) = 1`.
    have h0 : ∀ i : Fin M.rank, False := fun i => by have := i.isLt; omega
    refine ⟨fun i => (h0 i).elim, fun i => (h0 i).elim, ?_⟩
    rw [Finset.prod_eq_one (fun i _ => (h0 i).elim)]
    have hZ : M.zPoly = 1 := by
      ext k
      match k with
      | 0 => simp [M.zPoly_coeff_zero]
      | k + 1 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_one, show k + 1 ≠ 0 by omega, ↓reduceIte]
    rw [hZ, Polynomial.map_one]
  · -- Rank `1`: `Z_M(t) = 1 + t = X - (-1)`.
    refine ⟨fun _ => (-1 : ℝ), fun _ => by norm_num, ?_⟩
    have hprod : (∏ _i : Fin M.rank, (Polynomial.X - Polynomial.C ((-1 : ℝ)))) =
        Polynomial.X + 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr1, pow_one, map_neg, map_one,
        sub_neg_eq_add]
    rw [hprod]
    have hZ : M.zPoly = Polynomial.X + 1 := by
      ext k
      have hc1 : M.zPoly.coeff 1 = 1 := by rw [← hr1]; exact M.zPoly_coeff_top
      match k with
      | 0 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        simp [M.zPoly_coeff_zero]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        simp [hc1]
      | k + 2 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
          show k + 2 ≠ 0 by omega, show 1 ≠ k + 2 by omega, ↓reduceIte, add_zero]
    rw [hZ, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  · -- Rank `2`: `Z_M(t) = 1 + z₁ t + t²`, `z₁ ≥ 2`.
    have hz1_ge2 : (2 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := rank_le_card_hyperplanes M (by omega)
      have h3 : (2 : ℤ) ≤ M.zPoly.coeff 1 := by
        rw [h1]; exact_mod_cast (by omega : 2 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    obtain ⟨r₀, r₁, hr0', hr1', hfac⟩ := quad_real_factor (M.zPoly.coeff 1 : ℝ) hz1_ge2
    let roots : Fin M.rank → ℝ := fun i => if i.val = 0 then r₀ else r₁
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> assumption, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp [roots]
    rw [hprod, hfac]
    have hZ : M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X + Polynomial.X ^ 2 := by
      ext k
      have hc2 : M.zPoly.coeff 2 = 1 := by rw [← hr2]; exact M.zPoly_coeff_top
      match k with
      | 0 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [M.zPoly_coeff_zero]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp
      | 2 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [hc2]
      | k + 3 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show k + 3 ≠ 0 by omega, show 1 ≠ k + 3 by omega, show k + 3 ≠ 2 by omega, ↓reduceIte]
        ring
    conv_lhs => rw [hZ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast]
    ring
  · -- Rank `3`: `Z_M(t) = (t + 1)(t² + (z₁ - 1) t + 1)`, `z₁ ≥ 3`.
    have hz1_ge3 : (3 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := rank_le_card_hyperplanes M (by omega)
      have h3 : (3 : ℤ) ≤ M.zPoly.coeff 1 := by
        rw [h1]; exact_mod_cast (by omega : 3 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    obtain ⟨r₁, r₂, hr1', hr2', hfac⟩ := quad_real_factor ((M.zPoly.coeff 1 : ℝ) - 1) (by linarith)
    let roots : Fin M.rank → ℝ := fun i => if i.val = 0 then -1 else if i.val = 1 then r₁ else r₂
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> linarith, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        (Polynomial.X + 1) * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) =
          insert ⟨0, by omega⟩ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin M.rank)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp [roots, map_neg, map_one, sub_neg_eq_add]
    rw [hprod, hfac]
    have hZ : M.zPoly = 1 + Polynomial.C (M.zPoly.coeff 1) * Polynomial.X +
        Polynomial.C (M.zPoly.coeff 1) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
      ext k
      have hc2 : M.zPoly.coeff 2 = M.zPoly.coeff 1 := by
        have h := M.zPoly_coeff_symm (k := 1) (by omega); rwa [hr3] at h
      have hc3 : M.zPoly.coeff 3 = 1 := by rw [← hr3]; exact M.zPoly_coeff_top
      match k with
      | 0 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [M.zPoly_coeff_zero]
      | 1 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp
      | 2 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [hc2]
      | 3 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        simp [hc3]
      | k + 4 =>
        rw [M.zPoly_coeff_eq_zero_of_gt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show k + 4 ≠ 0 by omega, show 1 ≠ k + 4 by omega, show k + 4 ≠ 2 by omega,
          show k + 4 ≠ 3 by omega, ↓reduceIte]
        ring
    conv_lhs => rw [hZ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, map_sub]
    simp only [eq_intCast, map_one]
    ring
  · -- Rank `4`: `Z_M(t) = (t² + b₁ t + 1)(t² + b₂ t + 1)` with `2 ≤ b₂ ≤ b₁`.
    have hz1_ge4 : (4 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := rank_le_card_hyperplanes M (by omega)
      have h3 : (4 : ℤ) ≤ M.zPoly.coeff 1 := by
        rw [h1]; exact_mod_cast (by omega : 4 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    have hgamma : (0 : ℝ) ≤ (M.zPoly.coeff 2 : ℝ) - 2 * (M.zPoly.coeff 1 : ℝ) + 2 := by
      have h := M.zPoly_rank4_gamma2_nonneg_proof hr4
      exact_mod_cast h
    have hdisc : (0 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) ^ 2 - 4 * ((M.zPoly.coeff 2 : ℝ) - 2) := by
      have h := (M.zPoly_rank4_disc_nonneg_proof hr4).1
      exact_mod_cast h
    set z1 : ℝ := (M.zPoly.coeff 1 : ℝ)
    set z2 : ℝ := (M.zPoly.coeff 2 : ℝ)
    set s : ℝ := Real.sqrt (z1 ^ 2 - 4 * (z2 - 2))
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = z1 ^ 2 - 4 * (z2 - 2) := Real.sq_sqrt hdisc
    have hs_le : s ≤ z1 - 4 := by
      have hsq_le : s ^ 2 ≤ (z1 - 4) ^ 2 := by nlinarith
      nlinarith
    set b₁ : ℝ := (z1 + s) / 2
    set b₂ : ℝ := (z1 - s) / 2
    have hb1 : 2 ≤ b₁ := by dsimp only [b₁]; linarith
    have hb2 : 2 ≤ b₂ := by dsimp only [b₂]; linarith
    obtain ⟨r₀, r₁, hr0', hr1', hfac1⟩ := quad_real_factor b₁ hb1
    obtain ⟨r₂, r₃, hr2', hr3', hfac2⟩ := quad_real_factor b₂ hb2
    let roots : Fin M.rank → ℝ := fun i =>
      if i.val = 0 then r₀ else if i.val = 1 then r₁ else if i.val = 2 then r₂ else r₃
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> assumption, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        ((Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁)) *
        ((Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃)) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin M.rank))) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp only [roots, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide]
      ring
    rw [hprod, hfac1, hfac2]
    conv_lhs => rw [zPoly_eq_of_rank4 M hr4]
    have hsum_b : b₁ + b₂ = z1 := by dsimp only [b₁, b₂]; ring
    have hprod_b : b₁ * b₂ + 2 = z2 := by dsimp only [b₁, b₂]; nlinarith
    have hrew :
        (Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + 1) =
        1 + Polynomial.C (b₁ + b₂) * Polynomial.X + Polynomial.C (b₁ * b₂ + 2) * Polynomial.X ^ 2 +
          Polynomial.C (b₁ + b₂) * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      simp only [map_add, map_mul, map_ofNat]; ring
    rw [hrew, hsum_b, hprod_b]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, z1, z2]
    simp only [eq_intCast]
  · -- Rank `5`: `Z_M(t) = (t + 1)(t² + b₁ t + 1)(t² + b₂ t + 1)` with `2 ≤ b₂ ≤ b₁` from `γ₂ ≥ 0` and `Δ₅ ≥ 0`!
    have hz1_ge5 : (5 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) := by
      have h1 : M.zPoly.coeff 1 = ((M.slice M.botFlat Finset.univ (M.rank - 1)).card : ℤ) :=
        M.zPoly_coeff_one (by omega)
      have h2 := rank_le_card_hyperplanes M (by omega)
      have h3 : (5 : ℤ) ≤ M.zPoly.coeff 1 := by
        rw [h1]; exact_mod_cast (by omega : 5 ≤ (M.slice M.botFlat Finset.univ (M.rank - 1)).card)
      exact_mod_cast h3
    have hgamma : (0 : ℝ) ≤ (M.zPoly.coeff 2 : ℝ) - 3 * (M.zPoly.coeff 1 : ℝ) + 5 := by
      have h := zPoly_rank5_gamma2_nonneg M hr5
      exact_mod_cast h
    have hdisc : (0 : ℝ) ≤ (M.zPoly.coeff 1 : ℝ) ^ 2 + 2 * (M.zPoly.coeff 1 : ℝ) + 5 -
        4 * (M.zPoly.coeff 2 : ℝ) := by
      have h := (zPoly_rank5_disc_nonneg M hr5).1
      exact_mod_cast h
    set z1 : ℝ := (M.zPoly.coeff 1 : ℝ)
    set z2 : ℝ := (M.zPoly.coeff 2 : ℝ)
    set s : ℝ := Real.sqrt (z1 ^ 2 + 2 * z1 + 5 - 4 * z2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = z1 ^ 2 + 2 * z1 + 5 - 4 * z2 := Real.sq_sqrt hdisc
    have hs_le : s ≤ z1 - 5 := by
      have hsq_le : s ^ 2 ≤ (z1 - 5) ^ 2 := by nlinarith
      nlinarith
    set b₁ : ℝ := (z1 - 1 + s) / 2
    set b₂ : ℝ := (z1 - 1 - s) / 2
    have hb1 : 2 ≤ b₁ := by dsimp only [b₁]; linarith
    have hb2 : 2 ≤ b₂ := by dsimp only [b₂]; linarith
    obtain ⟨r₀, r₁, hr0', hr1', hfac1⟩ := quad_real_factor b₁ hb1
    obtain ⟨r₂, r₃, hr2', hr3', hfac2⟩ := quad_real_factor b₂ hb2
    let roots : Fin M.rank → ℝ := fun i =>
      if i.val = 0 then -1
      else if i.val = 1 then r₀
      else if i.val = 2 then r₁
      else if i.val = 3 then r₂
      else r₃
    refine ⟨roots, fun i => by dsimp only [roots]; split_ifs <;> linarith, ?_⟩
    have hprod : (∏ i : Fin M.rank, (Polynomial.X - Polynomial.C (roots i))) =
        (Polynomial.X + 1) *
          (((Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁)) *
           ((Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃))) := by
      have huniv : (Finset.univ : Finset (Fin M.rank)) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
            ({⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin M.rank)))) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      simp only [roots, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, map_neg, map_one, sub_neg_eq_add]
      ring
    rw [hprod, hfac1, hfac2]
    conv_lhs => rw [zPoly_eq_of_rank5 M hr5]
    have hsum_b : b₁ + b₂ + 1 = z1 := by dsimp only [b₁, b₂]; ring
    have hprod_b : b₁ * b₂ + b₁ + b₂ + 2 = z2 := by dsimp only [b₁, b₂]; nlinarith
    have hrew :
        (Polynomial.X + 1) *
          ((Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + 1) *
            (Polynomial.X ^ 2 + Polynomial.C b₂ * Polynomial.X + 1)) =
        1 + Polynomial.C (b₁ + b₂ + 1) * Polynomial.X +
          Polynomial.C (b₁ * b₂ + b₁ + b₂ + 2) * Polynomial.X ^ 2 +
          Polynomial.C (b₁ * b₂ + b₁ + b₂ + 2) * Polynomial.X ^ 3 +
          Polynomial.C (b₁ + b₂ + 1) * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
      simp only [map_add, map_mul, map_one, map_ofNat]; ring
    rw [hrew, hsum_b, hprod_b]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, z1, z2]
    simp only [eq_intCast]

/-- **Calibration 1 (`U_{5, 5}`):** Sharp equality witness attaining `γ₂(M) = 0` and `Δ₅(M) = 0`
with `Z_{U_{5, 5}}(t) = (1 + t)^5 = 1 + 5t + 10t² + 10t³ + 5t⁴ + t⁵`. -/
theorem zPoly_u55_calibration :
    ∃ M : FinMatroid (Fin 5),
      (∀ A : Finset (Fin 5), M.rk A = A.card) ∧
      M.IsSimple ∧ M.rank = 5 ∧
      M.zPoly = 1 + 5 * Polynomial.X + 10 * Polynomial.X ^ 2 +
        10 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
      M.zPoly.coeff 2 - 3 * M.zPoly.coeff 1 + 5 = 0 ∧
      M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 = 0 := by
  let M : FinMatroid (Fin 5) :=
    { rk := fun A => A.card
      rk_le_card := fun _ => le_rfl
      rk_mono := fun _ _ hAB => Finset.card_le_card hAB
      rk_submod := fun A B => (Finset.card_union_add_card_inter A B).le }
  have hS : M.IsSimple := fun _ _ => rfl
  have hrank : M.rank = 5 := by change (Finset.univ : Finset (Fin 5)).card = 5; decide
  have hall_flat : ∀ F : Finset (Fin 5), M.IsFlat F := fun F x hx => by
    change F.card < (insert x F).card
    rw [Finset.card_insert_of_notMem hx]; omega
  have hFk : ∀ k : ℕ, M.flats.filter (fun F => M.rk F = k) =
      (Finset.univ : Finset (Fin 5)).powersetCard k := by
    intro k; ext F
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨hall_flat F, h⟩⟩
  have hFsup : ∀ (L : Finset (Fin 5)) (k : ℕ), L.card ≤ k →
      (M.flats.filter (fun F => M.rk F = k ∧ L ⊆ F)).card =
        (5 - L.card).choose (k - L.card) := by
    intro L k hk
    have hset : M.flats.filter (fun F => M.rk F = k ∧ L ⊆ F) =
        Finset.univ.filter (fun F : Finset (Fin 5) => F.card = k ∧ L ⊆ F) := by
      ext F; simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hall_flat F, h⟩⟩
    rw [hset, card_superset_powersetCard L k hk, Fintype.card_fin]
  have hz1 : M.zPoly.coeff 1 = 5 := by
    rw [simple_rank5_z1_eq M hS hrank, hFk 4, Finset.card_powersetCard]
    decide
  have hz2 : M.zPoly.coeff 2 = 10 := by
    rw [simple_rank5_z2_eq M hS hrank, hFk 3, hFk 2]
    have hsum : ∑ L ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
        (((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
         ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun L hL => ?_
      have hLc : L.card = 2 := (Finset.mem_powersetCard.mp hL).2
      rw [hFsup L 4 (by omega), hFsup L 3 (by omega), hLc]
      norm_num
    rw [hsum, add_zero, Finset.card_powersetCard]
    decide
  have hZ : M.zPoly = 1 + 5 * Polynomial.X + 10 * Polynomial.X ^ 2 +
      10 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
    rw [zPoly_eq_of_rank5 M hrank, hz1, hz2]
    simp only [map_ofNat]
  refine ⟨M, fun _ => rfl, hS, hrank, hZ, by rw [hz1, hz2]; norm_num, by rw [hz1, hz2]; norm_num⟩

/-- **Calibration 2 (`U_{5, 7}`):** Simple, connected, non-two-plane rank-5 calibration witness
with `Z_{U_{5, 7}}(t) = 1 + 35t + 140t² + 140t³ + 35t⁴ + t⁵` and `Δ₅ = 740`. -/
theorem zPoly_u57_calibration :
    ∃ M : FinMatroid (Fin 7),
      (∀ A : Finset (Fin 7), M.rk A = min 5 A.card) ∧
      M.IsSimple ∧ M.IsConnected ∧ ¬ M.IsTwoPlaneUnion ∧ M.rank = 5 ∧
      M.zPoly = 1 + 35 * Polynomial.X + 140 * Polynomial.X ^ 2 +
        140 * Polynomial.X ^ 3 + 35 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
      M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 = 740 := by
  let M : FinMatroid (Fin 7) :=
    { rk := fun A => min 5 A.card
      rk_le_card := fun A => Nat.min_le_right 5 A.card
      rk_mono := fun A B hAB => by have := Finset.card_le_card hAB; omega
      rk_submod := fun A B => by
        have h := Finset.card_union_add_card_inter A B
        have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
        omega }
  have hS : M.IsSimple := fun A hA => by change min 5 A.card = A.card; omega
  have hrank : M.rank = 5 := by change min 5 (Finset.univ : Finset (Fin 7)).card = 5; decide
  have hconn : M.IsConnected := fun A hA1 hAc1 => by
    have hc : A.card + Aᶜ.card = 7 := by
      have h := Finset.card_compl A
      have hle : A.card ≤ 7 := by have := Finset.card_le_univ A; rwa [Fintype.card_fin] at this
      rw [Fintype.card_fin] at h; omega
    change 5 + 1 ≤ min 5 A.card + min 5 Aᶜ.card
    omega
  have hntp : ¬ M.IsTwoPlaneUnion := by
    rintro ⟨S₁, S₂, _, _, hr1, hr2, hu⟩
    change min 5 S₁.card = 3 at hr1
    change min 5 S₂.card = 3 at hr2
    have hle : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    rw [hu, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hflat_lt5 : ∀ (F : Finset (Fin 7)) (k : ℕ), k ≤ 4 →
      (M.IsFlat F ∧ M.rk F = k ↔ F.card = k) := by
    intro F k hk
    constructor
    · rintro ⟨_, hFk⟩; change min 5 F.card = k at hFk; omega
    · intro hFc
      refine ⟨fun x hx => ?_, by change min 5 F.card = k; omega⟩
      change min 5 F.card < min 5 (insert x F).card
      rw [Finset.card_insert_of_notMem hx, hFc]; omega
  have hFk : ∀ k : ℕ, k ≤ 4 → M.flats.filter (fun F => M.rk F = k) =
      (Finset.univ : Finset (Fin 7)).powersetCard k := by
    intro k hk; ext F
    simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact hflat_lt5 F k hk
  have hFsup : ∀ (L : Finset (Fin 7)) (k : ℕ), k ≤ 4 → L.card ≤ k →
      (M.flats.filter (fun F => M.rk F = k ∧ L ⊆ F)).card =
        (7 - L.card).choose (k - L.card) := by
    intro L k hk hLk
    have hset : M.flats.filter (fun F => M.rk F = k ∧ L ⊆ F) =
        Finset.univ.filter (fun F : Finset (Fin 7) => F.card = k ∧ L ⊆ F) := by
      ext F
      simp only [Finset.mem_filter, M.mem_flats_iff, Finset.mem_univ, true_and]
      have h := hflat_lt5 F k hk
      exact ⟨fun ⟨hf, hrk, hL⟩ => ⟨h.mp ⟨hf, hrk⟩, hL⟩,
        fun ⟨hc, hL⟩ => ⟨(h.mpr hc).1, (h.mpr hc).2, hL⟩⟩
    rw [hset, card_superset_powersetCard L k hLk, Fintype.card_fin]
  have hz1 : M.zPoly.coeff 1 = 35 := by
    rw [simple_rank5_z1_eq M hS hrank, hFk 4 (by omega), Finset.card_powersetCard]
    decide
  have hz2 : M.zPoly.coeff 2 = 140 := by
    rw [simple_rank5_z2_eq M hS hrank, hFk 3 (by omega), hFk 2 (by omega)]
    have hsum : ∑ L ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2,
        (((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
         ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ)) = 105 := by
      calc ∑ L ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2,
            (((M.flats.filter (fun H => M.rk H = 4 ∧ L ⊆ H)).card : ℤ) -
             ((M.flats.filter (fun P => M.rk P = 3 ∧ L ⊆ P)).card : ℤ))
            = ∑ _L ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2, (5 : ℤ) := by
              refine Finset.sum_congr rfl fun L hL => ?_
              have hLc : L.card = 2 := (Finset.mem_powersetCard.mp hL).2
              rw [hFsup L 4 (by omega) (by omega), hFsup L 3 (by omega) (by omega), hLc]
              decide
        _ = 105 := by rw [Finset.sum_const, Finset.card_powersetCard]; decide
    have hc3 : (((Finset.univ : Finset (Fin 7)).powersetCard 3).card : ℤ) = 35 := by
      rw [Finset.card_powersetCard]; decide
    rw [hc3, hsum]; norm_num
  have hZ : M.zPoly = 1 + 35 * Polynomial.X + 140 * Polynomial.X ^ 2 +
      140 * Polynomial.X ^ 3 + 35 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
    rw [zPoly_eq_of_rank5 M hrank, hz1, hz2]
    simp only [map_ofNat]
  refine ⟨M, fun _ => rfl, hS, hconn, hntp, hrank, hZ, by rw [hz1, hz2]; norm_num⟩

end ZmRank5RealRoots
