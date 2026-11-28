module

public import ZmRank5RealRoots.Rank4Gamma2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.FieldSimp

/-!
# Lemma 4.1: Rank-3 Disjoint Line-Pair Lower Bound (`p₁(N) ≥ 2(W₂(N) - W₁(N))`)

Proves:
1. Pure algebraic inequality `phi_sub_d0_nonneg` (Section 4 Cases 1, 2a, 2b).
2. `rank3_p1_ge_two_excess_proof`: for every simple rank-3 matroid `N ≇ U_{3, 4}`,
   `2 * (W₂(N) - W₁(N)) ≤ p₁(N)`.
3. `rank3_u34_exact`: for `N ≅ U_{3, 4}`, `W₁(N) = 4`, `W₂(N) = 6`, `p₁(N) = 3`
   (hence `2 * (W₂(N) - W₁(N)) ≤ p₁(N) + 1` unconditionally for all simple rank-3 matroids).
4. Contraction transfer `contractFlat_singleton_disjointLinePairs`: in a simple rank-4 matroid `M`,
   the disjoint line pairs of `si(M / p) = M.contractFlat {p}` count exactly the unordered pairs
   `{H₁, H₂}` of hyperplanes of `M` whose intersection is `{p}`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots.FinMatroid

/-! ### 1. Pure Algebraic Core of Lemma 4.1 (Cases 1, 2a, 2b over `ℚ`) -/

private lemma sum_lt_pairs_eq {k : ℕ} (f : Fin k → ℚ) :
    (2 : ℚ) * (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), f i * f j) =
      (∑ i : Fin k, f i) ^ 2 - ∑ i : Fin k, (f i) ^ 2 := by
  have hsq : (∑ i : Fin k, f i) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, f i * f j := by
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hsplit : ∀ i : Fin k,
      ∑ j : Fin k, f i * f j =
        (f i) ^ 2 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), f i * f j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), f i * f j) := by
    intro i
    have hpart : (Finset.univ : Finset (Fin k)) =
        insert i (Finset.univ.filter (fun j : Fin k => i < j) ∪
                  Finset.univ.filter (fun j : Fin k => j < i)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
    have hni : i ∉ Finset.univ.filter (fun j : Fin k => i < j) ∪
        Finset.univ.filter (fun j : Fin k => j < i) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => i < j))
        (Finset.univ.filter (fun j : Fin k => j < i)) := by
      refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [hpart, Finset.sum_insert hni, Finset.sum_union hdisj]
    ring
  have hgt_eq :
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), f i * f j =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), f i * f j := by
    have h1 : ∀ i : Fin k,
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), f i * f j =
          ∑ j : Fin k, if j < i then f i * f j else 0 := fun i => by rw [Finset.sum_filter]
    have h2 : ∀ i : Fin k,
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), f i * f j =
          ∑ j : Fin k, if i < j then f i * f j else 0 := fun i => by rw [Finset.sum_filter]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hgt_eq]
  ring

lemma two_mul_choose_two (t : ℕ) : 2 * Nat.choose t 2 = t * (t - 1) := by
  induction t with
  | zero => rfl
  | succ s ih =>
    cases s with
    | zero => rfl
    | succ u =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma card_lt_pairs (k : ℕ) :
    (∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card : ℚ) =
      (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  have h := sum_lt_pairs_eq (k := k) (fun _ : Fin k => (1 : ℚ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith

private lemma phi_case2a_iv {k r d₀ m0 : ℕ} (hk4 : 4 ≤ k) (hr : 2 ≤ r)
    (hm0_ge2 : 2 ≤ m0) (hm0_le : m0 ≤ k - 2)
    (h5 : ((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ) ^ 2 +
      (d₀ : ℚ) * (m0 : ℚ) * ((m0 : ℚ) - 1) ≤ ((k : ℚ) - 1) * (r : ℚ)) :
    (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) ^ 2 - (r : ℚ)) +
      2 * ((m0 : ℚ) - 1) * ((m0 : ℚ) - (k : ℚ) + 1) - (d₀ : ℚ) := by
  have hk4_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
  have hr_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hm0_q : (2 : ℚ) ≤ (m0 : ℚ) := by exact_mod_cast hm0_ge2
  have hm0_le_q : (m0 : ℚ) ≤ (k : ℚ) - 2 := by
    have : (m0 : ℚ) ≤ ((k - 2 : ℕ) : ℚ) := by exact_mod_cast hm0_le
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
  have hkm_pos : (0 : ℚ) < (k : ℚ) - (m0 : ℚ) := by linarith
  have hm0p : (0 : ℚ) < (m0 : ℚ) := by linarith
  set δ : ℚ := (m0 : ℚ) * ((k : ℚ) - 1) / ((k : ℚ) - (m0 : ℚ)) - (r : ℚ) with hδ_def
  have h5_rew : (d₀ : ℚ) * (m0 : ℚ) ^ 2 * ((m0 : ℚ) - 1) ≤
      (r : ℚ) * ((k : ℚ) - (m0 : ℚ)) * δ := by
    have hmul := mul_le_mul_of_nonneg_left h5 hm0p.le
    have hid : (m0 : ℚ) * (((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ) ^ 2) =
        ((k : ℚ) - (m0 : ℚ)) * (r : ℚ) ^ 2 := by
      field_simp [hm0p.ne']
    have hid2 : (m0 : ℚ) * (((k : ℚ) - 1) * (r : ℚ)) - ((k : ℚ) - (m0 : ℚ)) * (r : ℚ) ^ 2 =
        (r : ℚ) * ((k : ℚ) - (m0 : ℚ)) * δ := by
      rw [hδ_def]; field_simp [hkm_pos.ne']
    rw [mul_add, hid] at hmul
    have h3 : (m0 : ℚ) * ((d₀ : ℚ) * (m0 : ℚ) * ((m0 : ℚ) - 1)) =
        (d₀ : ℚ) * (m0 : ℚ) ^ 2 * ((m0 : ℚ) - 1) := by ring
    linarith
  have hδ_nn : 0 ≤ δ := by
    have hd0nn : (0 : ℚ) ≤ (d₀ : ℚ) := Nat.cast_nonneg d₀
    have hm0m1 : (0 : ℚ) ≤ (m0 : ℚ) - 1 := by linarith
    have h1 : (0 : ℚ) ≤ (d₀ : ℚ) * (m0 : ℚ) ^ 2 * ((m0 : ℚ) - 1) := by positivity
    have h2 : (0 : ℚ) < (r : ℚ) * ((k : ℚ) - (m0 : ℚ)) := mul_pos hr_pos hkm_pos
    exact nonneg_of_mul_nonneg_right (le_trans h1 h5_rew) h2
  have hr_upper : (r : ℚ) * ((k : ℚ) - (m0 : ℚ)) ≤ (m0 : ℚ) * ((k : ℚ) - 1) := by
    have hid : (r : ℚ) * ((k : ℚ) - (m0 : ℚ)) + ((k : ℚ) - (m0 : ℚ)) * δ =
        (m0 : ℚ) * ((k : ℚ) - 1) := by
      rw [hδ_def]; field_simp [hkm_pos.ne']; ring
    have hnn : 0 ≤ ((k : ℚ) - (m0 : ℚ)) * δ := mul_nonneg hkm_pos.le hδ_nn
    linarith
  have hd0_bound : (d₀ : ℚ) ≤ ((k : ℚ) - 1) / ((m0 : ℚ) * ((m0 : ℚ) - 1)) * δ := by
    have hden : (0 : ℚ) < (m0 : ℚ) * ((m0 : ℚ) - 1) := mul_pos hm0p (by linarith)
    have h1 : (d₀ : ℚ) * (m0 : ℚ) ^ 2 * ((m0 : ℚ) - 1) ≤
        (m0 : ℚ) * ((k : ℚ) - 1) * δ := le_trans h5_rew (mul_le_mul_of_nonneg_right hr_upper hδ_nn)
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have h2 : (d₀ : ℚ) * ((m0 : ℚ) * ((m0 : ℚ) - 1)) * (m0 : ℚ) ≤ ((k : ℚ) - 1) * δ * (m0 : ℚ) := by
      linarith
    exact le_of_mul_le_mul_right h2 hm0p
  have hdecomp : (m0 : ℚ) ^ 2 - (r : ℚ) =
      (m0 : ℚ) * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) / ((k : ℚ) - (m0 : ℚ)) + δ := by
    rw [hδ_def]; field_simp [hkm_pos.ne']; ring
  have hbrk1 : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ))) - 2 := by
    have hfrac : (2 : ℚ) / ((k : ℚ) - 2) ≤ (m0 : ℚ) / ((k : ℚ) - (m0 : ℚ)) := by
      rw [div_le_div_iff₀ (by linarith) hkm_pos]; nlinarith
    have hbpos : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac hbpos
    have hstep : ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * (2 / ((k : ℚ) - 2)) - 2 =
        (k : ℚ) * ((k : ℚ) - 3) / ((k : ℚ) - 2) := by
      field_simp [(by linarith : (k : ℚ) - 2 ≠ 0)]; ring
    have hpos2 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 3) / ((k : ℚ) - 2) :=
      div_nonneg (by nlinarith) (by linarith)
    linarith
  have hbrk2 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 -
      ((k : ℚ) - 1) / ((m0 : ℚ) * ((m0 : ℚ) - 1)) := by
    have hden : (2 : ℚ) ≤ (m0 : ℚ) * ((m0 : ℚ) - 1) := by nlinarith
    have hfrac : ((k : ℚ) - 1) / ((m0 : ℚ) * ((m0 : ℚ) - 1)) ≤ ((k : ℚ) - 1) / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    nlinarith
  have hfactor_nn : (0 : ℚ) ≤ ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hrew : ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) ^ 2 - (r : ℚ)) +
      2 * ((m0 : ℚ) - 1) * ((m0 : ℚ) - (k : ℚ) + 1) - (d₀ : ℚ) =
      (((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ))) - 2) *
        (((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ))) +
      (((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * δ - (d₀ : ℚ)) := by
    rw [hdecomp]; ring
  rw [hrew]
  have hterm1 := mul_nonneg hbrk1 hfactor_nn
  have hterm2 : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * δ - (d₀ : ℚ) := by
    have hmul := mul_nonneg hbrk2 hδ_nn
    rw [sub_mul] at hmul
    linarith
  linarith

private lemma phi_case2b_i {k r : ℕ} (hk : 3 ≤ k)
    (m : Fin k → ℕ) (hm_mono : Monotone m)
    (hm0_ge2 : 2 ≤ m ⟨0, by omega⟩)
    (hr_le_m01 : r ≤ m ⟨0, by omega⟩ * m ⟨1, by omega⟩)
    (hcase1 : k - 1 ≤ m ⟨0, by omega⟩ ∨ m ⟨0, by omega⟩ + 1 ≤ m ⟨1, by omega⟩) :
    (0 : ℚ) ≤
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) -
        2 * (1 + (∑ i : Fin k, (m i : ℚ)) - (k : ℚ) - (r : ℚ)) := by
  set m0 : ℕ := m ⟨0, by omega⟩
  set m1 : ℕ := m ⟨1, by omega⟩
  have hk_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hm0_q : (2 : ℚ) ≤ (m0 : ℚ) := by exact_mod_cast hm0_ge2
  have hm0_le_m1 : m0 ≤ m1 := hm_mono (by rw [Fin.le_def]; dsimp; omega)
  have hm0_le_m1_q : (m0 : ℚ) ≤ (m1 : ℚ) := by exact_mod_cast hm0_le_m1
  let m' : Fin k → ℚ := fun i => if i = ⟨0, by omega⟩ then (m0 : ℚ) else (m1 : ℚ)
  have hm'_le : ∀ i : Fin k, m' i ≤ (m i : ℚ) := fun i => by
    dsimp only [m']
    split_ifs with hi
    · subst hi; exact le_rfl
    · have hi1 : (⟨1, by omega⟩ : Fin k) ≤ i := by
        rw [Fin.le_def]; dsimp; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega
      exact_mod_cast hm_mono hi1
  have hm'_ge2 : ∀ i : Fin k, (2 : ℚ) ≤ m' i := fun i => by
    dsimp only [m']; split_ifs
    · exact hm0_q
    · linarith
  let a : Fin k → ℚ := fun i => (m i : ℚ) - m' i
  have ha_nn : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (hm'_le i)
  have hpair_ge :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), m' i * m' j) -
        2 * (∑ i : Fin k, m' i) ≤
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (m i : ℚ) * (m j : ℚ)) -
        2 * (∑ i : Fin k, (m i : ℚ)) := by
    have h1 : ∀ i : Fin k, (m i : ℚ) = m' i + a i := fun i => by dsimp only [a]; ring
    have hexp :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (m i : ℚ) * (m j : ℚ)) -
          (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), m' i * m' j) =
          (∑ i : Fin k, a i * ((∑ j : Fin k, m' j) - m' i)) +
          (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), a i * a j) := by
      have h2a := sum_lt_pairs_eq (fun i : Fin k => (m i : ℚ))
      have h2b := sum_lt_pairs_eq m'
      have h2c := sum_lt_pairs_eq a
      have hsum_eq : ∑ i : Fin k, (m i : ℚ) = (∑ i : Fin k, m' i) + ∑ i : Fin k, a i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h1 i
      have hsq_eq : ∑ i : Fin k, (m i : ℚ) ^ 2 =
          (∑ i : Fin k, m' i ^ 2) + 2 * (∑ i : Fin k, a i * m' i) + ∑ i : Fin k, a i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h1 i]; ring
      have hlin : ∑ i : Fin k, a i * ((∑ j : Fin k, m' j) - m' i) =
          (∑ i : Fin k, a i) * (∑ j : Fin k, m' j) - ∑ i : Fin k, a i * m' i := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, Finset.sum_mul]
      have hsq_exp : ((∑ i : Fin k, m' i) + ∑ i : Fin k, a i) ^ 2 =
          (∑ i : Fin k, m' i) ^ 2 + 2 * ((∑ i : Fin k, a i) * (∑ j : Fin k, m' j)) +
            (∑ i : Fin k, a i) ^ 2 := by ring
      rw [hsum_eq, hsq_eq, hsq_exp] at h2a
      linarith
    have hterm1 : (2 : ℚ) * (∑ i : Fin k, a i) ≤ ∑ i : Fin k, a i * ((∑ j : Fin k, m' j) - m' i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdeg_ge : (2 : ℚ) ≤ (∑ j : Fin k, m' j) - m' i := by
        have hsum_ge : ∑ j ∈ Finset.univ.erase i, (2 : ℚ) ≤ ∑ j ∈ Finset.univ.erase i, m' j :=
          Finset.sum_le_sum fun j _ => hm'_ge2 j
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
        have hsplit : (∑ j : Fin k, m' j) - m' i = ∑ j ∈ Finset.univ.erase i, m' j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
        rw [hsplit]
        have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hsum_ge
        linarith
      nlinarith [ha_nn i]
    have hterm2 : (0 : ℚ) ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), a i * a j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn i) (ha_nn j)
    have hsum_diff : ∑ i : Fin k, (m i : ℚ) - ∑ i : Fin k, m' i = ∑ i : Fin k, a i := by
      rw [← Finset.sum_sub_distrib]
    linarith
  have hm'_sum : ∑ i : Fin k, m' i = (m0 : ℚ) + ((k : ℚ) - 1) * (m1 : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
    have h0 : m' ⟨0, by omega⟩ = (m0 : ℚ) := by simp [m']
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), m' i = ((k : ℚ) - 1) * (m1 : ℚ) := by
      calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), m' i
            = ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (m1 : ℚ) :=
              Finset.sum_congr rfl fun i hi => by simp [m', (Finset.mem_erase.mp hi).1]
        _ = ((k - 1 : ℕ) : ℚ) * (m1 : ℚ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((k : ℚ) - 1) * (m1 : ℚ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h0, hrest]
  have hm'_sq : ∑ i : Fin k, m' i ^ 2 = (m0 : ℚ) ^ 2 + ((k : ℚ) - 1) * (m1 : ℚ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
    have h0 : m' ⟨0, by omega⟩ ^ 2 = (m0 : ℚ) ^ 2 := by simp [m']
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), m' i ^ 2 = ((k : ℚ) - 1) * (m1 : ℚ) ^ 2 := by
      calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), m' i ^ 2
            = ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (m1 : ℚ) ^ 2 :=
              Finset.sum_congr rfl fun i hi => by simp [m', (Finset.mem_erase.mp hi).1]
        _ = ((k - 1 : ℕ) : ℚ) * (m1 : ℚ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((k : ℚ) - 1) * (m1 : ℚ) ^ 2 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h0, hrest]
  have hΦ_m' :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), m' i * m' j) -
        (k : ℚ) * ((k : ℚ) - 1) / 2 * ((m0 : ℚ) * (m1 : ℚ)) -
        2 * (1 + (∑ i : Fin k, m' i) - (k : ℚ) - (m0 : ℚ) * (m1 : ℚ)) =
        ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) * ((m1 : ℚ) - (m0 : ℚ)) -
          2 * ((k : ℚ) - 1 - (m0 : ℚ)) * ((m1 : ℚ) - 1) := by
    have h2 := sum_lt_pairs_eq m'
    rw [hm'_sum, hm'_sq] at h2
    rw [hm'_sum]
    have hlin : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), m' i * m' j) =
        (((m0 : ℚ) + ((k : ℚ) - 1) * (m1 : ℚ)) ^ 2 -
          ((m0 : ℚ) ^ 2 + ((k : ℚ) - 1) * (m1 : ℚ) ^ 2)) / 2 := by linarith
    rw [hlin]; ring
  have hr_le_q : (r : ℚ) ≤ (m0 : ℚ) * (m1 : ℚ) := by exact_mod_cast hr_le_m01
  have hcoef_r : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith
  have hΦ_ge_m' :
      ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) * ((m1 : ℚ) - (m0 : ℚ)) -
          2 * ((k : ℚ) - 1 - (m0 : ℚ)) * ((m1 : ℚ) - 1) ≤
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) -
        2 * (1 + (∑ i : Fin k, (m i : ℚ)) - (k : ℚ) - (r : ℚ)) := by
    have hsub :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) =
          (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (m i : ℚ) * (m j : ℚ)) -
            (k : ℚ) * ((k : ℚ) - 1) / 2 * (r : ℚ) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_mul, card_lt_pairs k]
    rw [hsub, ← hΦ_m']
    have hrmul : ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * (r : ℚ) ≤
        ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) * (m1 : ℚ)) :=
      mul_le_mul_of_nonneg_left hr_le_q hcoef_r
    linarith
  have hm1_q : (2 : ℚ) ≤ (m1 : ℚ) := by linarith
  rcases hcase1 with hm0_big | hm1_gt
  · have hm0_big_q : (k : ℚ) - 1 ≤ (m0 : ℚ) := by
      have : ((k - 1 : ℕ) : ℚ) ≤ (m0 : ℚ) := by exact_mod_cast hm0_big
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have h1 : (0 : ℚ) ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) * ((m1 : ℚ) - (m0 : ℚ)) := by
      have hc1 : (0 : ℚ) ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 := by nlinarith
      have hc2 : (0 : ℚ) ≤ (m1 : ℚ) * ((m1 : ℚ) - (m0 : ℚ)) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h2 : 2 * ((k : ℚ) - 1 - (m0 : ℚ)) * ((m1 : ℚ) - 1) ≤ 0 := by nlinarith
    linarith
  · have hdiff1 : (1 : ℚ) ≤ (m1 : ℚ) - (m0 : ℚ) := by
      have : (m0 : ℚ) + 1 ≤ (m1 : ℚ) := by exact_mod_cast hm1_gt
      linarith
    have hquad : (0 : ℚ) ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 - 2 * ((k : ℚ) - 3) := by
      have hid : ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 - 2 * ((k : ℚ) - 3) =
          ((k : ℚ) - 7 / 2) ^ 2 / 2 + 7 / 8 := by ring
      rw [hid]; positivity
    have h1 : ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) ≤
        ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) * ((m1 : ℚ) - (m0 : ℚ)) := by
      have hnn : (0 : ℚ) ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) := by nlinarith
      nlinarith
    have h2 : 2 * ((k : ℚ) - 1 - (m0 : ℚ)) * ((m1 : ℚ) - 1) ≤ 2 * ((k : ℚ) - 3) * (m1 : ℚ) := by
      nlinarith
    have h3 : 2 * ((k : ℚ) - 3) * (m1 : ℚ) ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 * (m1 : ℚ) := by
      nlinarith
    linarith

private lemma phi_case2b_ii {k r : ℕ} (hk4 : 4 ≤ k) (hr : 2 ≤ r)
    (m : Fin k → ℕ) (hm_mono : Monotone m)
    (hm0_ge2 : 2 ≤ m ⟨0, by omega⟩) (hm0_le : m ⟨0, by omega⟩ ≤ k - 2)
    (hm1_eq : m ⟨1, by omega⟩ = m ⟨0, by omega⟩)
    (hr_le_m01 : r ≤ m ⟨0, by omega⟩ * m ⟨1, by omega⟩)
    (hall : ¬ ∀ i : Fin k, m i = m ⟨0, by omega⟩)
    (hpair_ineq : (∑ i : Fin k, (r : ℚ) / (m i : ℚ)) ≤ (r : ℚ) + (k : ℚ) - 1) :
    (0 : ℚ) ≤
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) -
        2 * (1 + (∑ i : Fin k, (m i : ℚ)) - (k : ℚ) - (r : ℚ)) := by
  have : NeZero k := ⟨by omega⟩
  set m0 : ℕ := m ⟨0, by omega⟩
  have hk4_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
  have hr_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hm0_q : (2 : ℚ) ≤ (m0 : ℚ) := by exact_mod_cast hm0_ge2
  have hm0_le_q : (m0 : ℚ) ≤ (k : ℚ) - 2 := by
    have : (m0 : ℚ) ≤ ((k - 2 : ℕ) : ℚ) := by exact_mod_cast hm0_le
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
  have hr_le_sq : (r : ℚ) ≤ (m0 : ℚ) ^ 2 := by
    have h2 : r ≤ m0 * m0 := by simpa [hm1_eq] using hr_le_m01
    have h2q : (r : ℚ) ≤ (m0 : ℚ) * (m0 : ℚ) := by exact_mod_cast h2
    linarith [sq (m0 : ℚ)]
  have hΦ_rewrite :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) =
        ((∑ i : Fin k, (m i : ℚ)) ^ 2 - (∑ i : Fin k, (m i : ℚ) ^ 2)) / 2 -
          (k : ℚ) * ((k : ℚ) - 1) / 2 * (r : ℚ) := by
    have hsub :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) =
          (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (m i : ℚ) * (m j : ℚ)) -
            (∑ i : Fin k, ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℚ)) * (r : ℚ) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_mul]
    rw [hsub, card_lt_pairs k]
    have h2 := sum_lt_pairs_eq (fun i : Fin k => (m i : ℚ))
    linarith
  let a : Fin k → ℕ := fun i => m i - m0
  have hm_eq_a : ∀ i : Fin k, (m i : ℚ) = (m0 : ℚ) + (a i : ℚ) := fun i => by
    have hle : m0 ≤ m i := hm_mono (Fin.zero_le i)
    dsimp only [a]; rw [Nat.cast_sub hle]; ring
  let S : ℕ := ∑ i : Fin k, a i
  have hS_pos : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    have ha0 : ∀ i : Fin k, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff.mp hS0) i (Finset.mem_univ i)
    apply hall
    intro i
    have hle : m0 ≤ m i := hm_mono (Fin.zero_le i)
    have := ha0 i; dsimp only [a] at this; omega
  have h6 :
      ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) ^ 2 - (r : ℚ)) -
        2 * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) +
        (((k : ℚ) - 1) * (m0 : ℚ) - 2) * (S : ℚ) ≤
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) -
        2 * (1 + (∑ i : Fin k, (m i : ℚ)) - (k : ℚ) - (r : ℚ)) := by
    rw [hΦ_rewrite]
    have hsum_m : ∑ i : Fin k, (m i : ℚ) = (k : ℚ) * (m0 : ℚ) + (S : ℚ) := by
      simp_rw [hm_eq_a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, S, Nat.cast_sum]
    have hsq_m : ∑ i : Fin k, (m i : ℚ) ^ 2 =
        (k : ℚ) * (m0 : ℚ) ^ 2 + 2 * (m0 : ℚ) * (S : ℚ) + ∑ i : Fin k, (a i : ℚ) ^ 2 := by
      have h1 : ∀ i : Fin k, (m i : ℚ) ^ 2 =
          (m0 : ℚ) ^ 2 + 2 * (m0 : ℚ) * (a i : ℚ) + (a i : ℚ) ^ 2 := fun i => by
        rw [hm_eq_a i]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, S, Nat.cast_sum]
    have hpair_a : (0 : ℚ) ≤ (S : ℚ) ^ 2 - ∑ i : Fin k, (a i : ℚ) ^ 2 := by
      have h := sum_lt_pairs_eq (fun i : Fin k => (a i : ℚ))
      have hnn : (0 : ℚ) ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (a i : ℚ) * (a j : ℚ) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
      have hSc : (S : ℚ) = ∑ i : Fin k, (a i : ℚ) := by dsimp only [S]; push_cast; rfl
      rw [hSc]; linarith
    rw [hsum_m, hsq_m]
    have hid : (((k : ℚ) * (m0 : ℚ) + (S : ℚ)) ^ 2 -
        ((k : ℚ) * (m0 : ℚ) ^ 2 + 2 * (m0 : ℚ) * (S : ℚ) + ∑ i : Fin k, (a i : ℚ) ^ 2)) / 2 -
        (k : ℚ) * ((k : ℚ) - 1) / 2 * (r : ℚ) -
        2 * (1 + ((k : ℚ) * (m0 : ℚ) + (S : ℚ)) - (k : ℚ) - (r : ℚ)) =
        ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) ^ 2 - (r : ℚ)) -
          2 * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) +
          (((k : ℚ) - 1) * (m0 : ℚ) - 2) * (S : ℚ) +
          ((S : ℚ) ^ 2 - ∑ i : Fin k, (a i : ℚ) ^ 2) / 2 := by ring
    linarith
  by_cases hS2 : 2 ≤ S
  · have hS2_q : (2 : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS2
    have hcoef1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith
    have hcoef2 : (0 : ℚ) ≤ ((k : ℚ) - 1) * (m0 : ℚ) - 2 := by nlinarith
    have ht1 : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) ^ 2 - (r : ℚ)) :=
      mul_nonneg hcoef1 (by linarith)
    have ht2 : 2 * (((k : ℚ) - 1) * (m0 : ℚ) - 2) ≤ (((k : ℚ) - 1) * (m0 : ℚ) - 2) * (S : ℚ) :=
      by nlinarith
    nlinarith
  · have hS1 : S = 1 := by omega
    have hS1_q : (S : ℚ) = 1 := by exact_mod_cast hS1
    by_cases h2m : k + 1 ≤ 2 * m0
    · have h2m_q : (k : ℚ) + 1 ≤ 2 * (m0 : ℚ) := by exact_mod_cast h2m
      have hcoef1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith
      have ht1 : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) ^ 2 - (r : ℚ)) :=
        mul_nonneg hcoef1 (by linarith)
      rw [hS1_q, mul_one] at h6
      nlinarith
    · have h2m_le : 2 * m0 ≤ k := by omega
      have h2m_q : 2 * (m0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h2m_le
      have hm_last : m ⟨k - 1, by omega⟩ = m0 + 1 := by
        by_contra hne
        have hle_last : m ⟨k - 1, by omega⟩ ≤ m0 := by
          have hge : m0 ≤ m ⟨k - 1, by omega⟩ := hm_mono (Fin.zero_le _)
          have ha_le : a ⟨k - 1, by omega⟩ ≤ S :=
            Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ _)
          dsimp only [a] at ha_le; omega
        have hall' : ∀ i : Fin k, m i = m0 := fun i => by
          have h1 : m0 ≤ m i := hm_mono (show (⟨0, by omega⟩ : Fin k) ≤ i by rw [Fin.le_def]; dsimp; omega)
          have h2 : m i ≤ m ⟨k - 1, by omega⟩ := hm_mono (show i ≤ ⟨k - 1, by omega⟩ by rw [Fin.le_def]; dsimp; omega)
          omega
        exact hall hall'
      have hm_init : ∀ i : Fin k, i ≠ ⟨k - 1, by omega⟩ → m i = m0 := by
        intro i hi
        have hsum_er : ∑ j ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), a j = 0 := by
          have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))
          have ha_last : a ⟨k - 1, by omega⟩ = 1 := by dsimp only [a]; omega
          change a ⟨k - 1, by omega⟩ + _ = S at h1
          omega
        have hai0 : a i = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum_er) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        have hge : m0 ≤ m i := hm_mono (Fin.zero_le i)
        dsimp only [a] at hai0; omega
      have hsum_inv : ∑ i : Fin k, (r : ℚ) / (m i : ℚ) =
          ((k : ℚ) - 1) * ((r : ℚ) / (m0 : ℚ)) + (r : ℚ) / ((m0 : ℚ) + 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
        have hrest : ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), (r : ℚ) / (m i : ℚ) =
            ((k : ℚ) - 1) * ((r : ℚ) / (m0 : ℚ)) := by
          calc ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), (r : ℚ) / (m i : ℚ)
                = ∑ _i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), (r : ℚ) / (m0 : ℚ) :=
                  Finset.sum_congr rfl fun i hi => by
                    rw [hm_init i (Finset.mem_erase.mp hi).1]
            _ = ((k - 1 : ℕ) : ℚ) * ((r : ℚ) / (m0 : ℚ)) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ((k : ℚ) - 1) * ((r : ℚ) / (m0 : ℚ)) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hrest, hm_last]; push_cast; ring
      rw [hsum_inv] at hpair_ineq
      have hm0p : (0 : ℚ) < (m0 : ℚ) := by linarith
      have hinv_lb : (1 : ℚ) / (m0 : ℚ) - 1 / (m0 : ℚ) ^ 2 ≤ 1 / ((m0 : ℚ) + 1) := by
        have h1 : (1 : ℚ) / (m0 : ℚ) - 1 / (m0 : ℚ) ^ 2 = ((m0 : ℚ) - 1) / (m0 : ℚ) ^ 2 := by
          field_simp [hm0p.ne']
        rw [h1, div_le_div_iff₀ (pow_pos hm0p 2) (by linarith)]
        nlinarith
      have hr_div_sq : (r : ℚ) / (m0 : ℚ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hr_le_sq
      have hkm_pos : (0 : ℚ) < (k : ℚ) - (m0 : ℚ) := by linarith
      have hr_bound : (r : ℚ) ≤ (m0 : ℚ) * (k : ℚ) / ((k : ℚ) - (m0 : ℚ)) := by
        have h1 : (r : ℚ) * (1 / (m0 : ℚ) - 1 / (m0 : ℚ) ^ 2) ≤ (r : ℚ) / ((m0 : ℚ) + 1) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_lb hr_pos.le
        have h2 : ((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ) ≤ (k : ℚ) := by
          have hid : ((k : ℚ) - 1) * ((r : ℚ) / (m0 : ℚ)) +
              (r : ℚ) * (1 / (m0 : ℚ) - 1 / (m0 : ℚ) ^ 2) - (r : ℚ) =
              ((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ) - (r : ℚ) / (m0 : ℚ) ^ 2 := by
            field_simp [hm0p.ne']; ring
          linarith
        rw [le_div_iff₀ hkm_pos]
        have hmul := mul_le_mul_of_nonneg_left h2 hm0p.le
        have hcancel : (m0 : ℚ) * (((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ)) =
            (r : ℚ) * ((k : ℚ) - (m0 : ℚ)) := by
          field_simp [hm0p.ne']
        linarith
      have hdiff_lb : ((m0 : ℚ) * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) - (m0 : ℚ)) /
          ((k : ℚ) - (m0 : ℚ)) ≤ (m0 : ℚ) ^ 2 - (r : ℚ) := by
        have hid : (m0 : ℚ) ^ 2 - (m0 : ℚ) * (k : ℚ) / ((k : ℚ) - (m0 : ℚ)) =
            ((m0 : ℚ) * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) - (m0 : ℚ)) /
            ((k : ℚ) - (m0 : ℚ)) := by
          field_simp [hkm_pos.ne']; ring
        linarith
      have hbrk1 : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ))) - 2 := by
        have hfrac : (2 : ℚ) / ((k : ℚ) - 2) ≤ (m0 : ℚ) / ((k : ℚ) - (m0 : ℚ)) := by
          rw [div_le_div_iff₀ (by linarith only [hk4_q]) hkm_pos]; nlinarith only [hk4_q, hm0_q, hm0_le_q]
        have hbpos : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith only [hk4_q]
        have hmul := mul_le_mul_of_nonneg_left hfrac hbpos
        have hstep : ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * (2 / ((k : ℚ) - 2)) - 2 =
            (k : ℚ) * ((k : ℚ) - 3) / ((k : ℚ) - 2) := by
          field_simp [(by linarith only [hk4_q] : (k : ℚ) - 2 ≠ 0)]; ring
        have hpos2 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 3) / ((k : ℚ) - 2) :=
          div_nonneg (mul_nonneg (by linarith only [hk4_q]) (by linarith only [hk4_q])) (by linarith only [hk4_q])
        linarith only [hmul, hstep, hpos2]
      have hbrk2 : (0 : ℚ) ≤ ((k : ℚ) - 1) * (m0 : ℚ) - 2 -
          ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ))) := by
        have hid : ((k : ℚ) - 1) * (m0 : ℚ) - 2 -
            ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ))) =
            ((k : ℚ) - 2 * (m0 : ℚ)) * (((k : ℚ) - 1) * (m0 : ℚ) - 4) / (2 * ((k : ℚ) - (m0 : ℚ))) := by
          field_simp [hkm_pos.ne']; ring
        rw [hid]
        exact div_nonneg (mul_nonneg (by linarith only [h2m_q]) (by nlinarith only [hk4_q, hm0_q]))
          (by linarith only [hkm_pos])
      have hfactor_nn : (0 : ℚ) ≤ ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) :=
        mul_nonneg (by linarith only [hm0_q]) (by linarith only [hm0_le_q])
      have hcoef1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith only [hk4_q]
      have hsubst := mul_le_mul_of_nonneg_left hdiff_lb hcoef1
      have hrew : ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) *
          (((m0 : ℚ) * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) - (m0 : ℚ)) / ((k : ℚ) - (m0 : ℚ))) -
          2 * ((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ)) + (((k : ℚ) - 1) * (m0 : ℚ) - 2) =
          (((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ))) - 2) *
            (((m0 : ℚ) - 1) * ((k : ℚ) - 1 - (m0 : ℚ))) +
          (((k : ℚ) - 1) * (m0 : ℚ) - 2 -
            ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * ((m0 : ℚ) / ((k : ℚ) - (m0 : ℚ)))) := by ring
      have hterm1 := mul_nonneg hbrk1 hfactor_nn
      rw [hS1_q, mul_one] at h6
      linarith only [h6, hsubst, hrew, hterm1, hbrk2]

private lemma phi_sub_d0_nonneg {k r d₀ : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r)
    (m : Fin k → ℕ) (hm_mono : Monotone m)
    (hm_pos : ∀ i, 1 ≤ m i) (hm_le_r : ∀ i, m i ≤ r)
    (hr_le_mk : ∀ i, r ≤ m i * (k - 1))
    (hr_le_m01 : r ≤ m ⟨0, by omega⟩ * m ⟨1, by omega⟩)
    (hd0_cond : 0 < d₀ → (∀ i, m i = m ⟨0, by omega⟩) ∧ m ⟨0, by omega⟩ ≤ k ∧ 2 ≤ m ⟨0, by omega⟩)
    (hpair_ineq :
      (∑ i : Fin k, (r : ℚ) / (m i : ℚ)) +
        (d₀ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1)) / (r : ℚ) ≤
        (r : ℚ) + (k : ℚ) - 1) :
    (0 : ℚ) ≤
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) -
        2 * (1 + (∑ i : Fin k, (m i : ℚ)) - (k : ℚ) - (r : ℚ)) - (d₀ : ℚ) := by
  set m0 : ℕ := m ⟨0, by omega⟩
  set m1 : ℕ := m ⟨1, by omega⟩
  have hk_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hr_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hΦ_rewrite :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) =
        ((∑ i : Fin k, (m i : ℚ)) ^ 2 - (∑ i : Fin k, (m i : ℚ) ^ 2)) / 2 -
          (k : ℚ) * ((k : ℚ) - 1) / 2 * (r : ℚ) := by
    have hsub :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) =
          (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (m i : ℚ) * (m j : ℚ)) -
            (∑ i : Fin k, ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℚ)) * (r : ℚ) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_mul]
    rw [hsub, card_lt_pairs k]
    have h2 := sum_lt_pairs_eq (fun i : Fin k => (m i : ℚ))
    linarith
  -- Helper: evaluate `Φ` when `m i = c` for all `i`.
  have hΦ_const : ∀ c : ℚ,
      (∀ i : Fin k, (m i : ℚ) = c) →
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((m i : ℚ) * (m j : ℚ) - (r : ℚ))) -
        2 * (1 + (∑ i : Fin k, (m i : ℚ)) - (k : ℚ) - (r : ℚ)) =
        ((k : ℚ) * ((k : ℚ) - 1) / 2 - 2) * (c ^ 2 - (r : ℚ)) + 2 * (c - 1) * (c - (k : ℚ) + 1) := by
    intro c hc
    rw [hΦ_rewrite]
    simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Case 1: `m0 = 1`.
  by_cases hm0_1 : m0 = 1
  · have hd0_0 : d₀ = 0 := by
      by_contra hne
      have := (hd0_cond (Nat.pos_of_ne_zero hne)).2.2
      omega
    have hm_rest : ∀ i : Fin k, i ≠ ⟨0, by omega⟩ → m i = r := by
      intro i hi
      have hi1 : (⟨1, by omega⟩ : Fin k) ≤ i := by
        rw [Fin.le_def]; dsimp
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        omega
      have h1 : r ≤ m1 := by
        have := hr_le_m01; rw [hm0_1, one_mul] at this; exact this
      have h2 : m1 ≤ m i := hm_mono hi1
      have h3 : m i ≤ r := hm_le_r i
      omega
    have hsum_m : ∑ i : Fin k, (m i : ℚ) = 1 + ((k : ℚ) - 1) * (r : ℚ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (m i : ℚ) =
          ((k : ℚ) - 1) * (r : ℚ) := by
        calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (m i : ℚ)
              = ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (r : ℚ) :=
                Finset.sum_congr rfl fun i hi => by exact_mod_cast hm_rest i (Finset.mem_erase.mp hi).1
          _ = ((k - 1 : ℕ) : ℚ) * (r : ℚ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ((k : ℚ) - 1) * (r : ℚ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hrest]
      have h0q : (m ⟨0, by omega⟩ : ℚ) = 1 := by exact_mod_cast hm0_1
      rw [h0q]
    have hsum_sq : ∑ i : Fin k, (m i : ℚ) ^ 2 = 1 + ((k : ℚ) - 1) * (r : ℚ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (m i : ℚ) ^ 2 =
          ((k : ℚ) - 1) * (r : ℚ) ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (m i : ℚ) ^ 2
              = ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (r : ℚ) ^ 2 :=
                Finset.sum_congr rfl fun i hi => by
                  have := hm_rest i (Finset.mem_erase.mp hi).1; rw [this]
          _ = ((k - 1 : ℕ) : ℚ) * (r : ℚ) ^ 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ((k : ℚ) - 1) * (r : ℚ) ^ 2 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hrest]
      have h0q : (m ⟨0, by omega⟩ : ℚ) = 1 := by exact_mod_cast hm0_1
      rw [h0q, one_pow]
    rw [hΦ_rewrite, hsum_m, hsum_sq, hd0_0, Nat.cast_zero, sub_zero]
    have hfac :
        ((1 + ((k : ℚ) - 1) * (r : ℚ)) ^ 2 - (1 + ((k : ℚ) - 1) * (r : ℚ) ^ 2)) / 2 -
          (k : ℚ) * ((k : ℚ) - 1) / 2 * (r : ℚ) -
          2 * (1 + (1 + ((k : ℚ) - 1) * (r : ℚ)) - (k : ℚ) - (r : ℚ)) =
        ((k : ℚ) - 2) * ((r : ℚ) - 1) * (((k : ℚ) - 1) * (r : ℚ) / 2 - 2) := by ring
    rw [hfac]
    have h1 : (0 : ℚ) ≤ (k : ℚ) - 2 := by linarith
    have h2 : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
    have h3 : (0 : ℚ) ≤ ((k : ℚ) - 1) * (r : ℚ) / 2 - 2 := by nlinarith
    positivity
  -- Henceforth `m0 ≥ 2`.
  have hm0_ge2 : 2 ≤ m0 := by have := hm_pos ⟨0, by omega⟩; omega
  have hm0_q : (2 : ℚ) ≤ (m0 : ℚ) := by exact_mod_cast hm0_ge2
  -- Split Case 2a (`∀ i, m i = m0`) vs Case 2b (not all equal).
  by_cases hall : ∀ i : Fin k, m i = m0
  · -- Case 2a: all `m i = m0 ≥ 2`.
    have hall_q : ∀ i : Fin k, (m i : ℚ) = (m0 : ℚ) := fun i => by exact_mod_cast hall i
    rw [hΦ_const (m0 : ℚ) hall_q]
    have hr_le_sq : (r : ℚ) ≤ (m0 : ℚ) ^ 2 := by
      have h1 : m1 = m0 := hall ⟨1, by omega⟩
      have h2 : r ≤ m0 * m0 := by simpa [h1] using hr_le_m01
      have h2q : (r : ℚ) ≤ (m0 : ℚ) * (m0 : ℚ) := by exact_mod_cast h2
      linarith [sq (m0 : ℚ)]
    -- Rewrite pair-counting inequality (5) when all `m i = m0`.
    have h5 : ((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ) ^ 2 +
        (d₀ : ℚ) * (m0 : ℚ) * ((m0 : ℚ) - 1) ≤ ((k : ℚ) - 1) * (r : ℚ) := by
      have hsum : ∑ i : Fin k, (r : ℚ) / (m i : ℚ) = (k : ℚ) * ((r : ℚ) / (m0 : ℚ)) := by
        simp_rw [hall_q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum] at hpair_ineq
      have hmul := mul_le_mul_of_nonneg_right hpair_ineq hr_pos.le
      have hcancel : (d₀ : ℚ) * ((m0 : ℚ) * ((m0 : ℚ) - 1)) / (r : ℚ) * (r : ℚ) =
          (d₀ : ℚ) * (m0 : ℚ) * ((m0 : ℚ) - 1) := by
        field_simp [hr_pos.ne']
      have h1 : (k : ℚ) * ((r : ℚ) / (m0 : ℚ)) * (r : ℚ) +
          (d₀ : ℚ) * (m0 : ℚ) * ((m0 : ℚ) - 1) ≤ ((r : ℚ) + (k : ℚ) - 1) * (r : ℚ) := by
        nlinarith [hmul, hcancel]
      have hdiff : ((k : ℚ) - (m0 : ℚ)) / (m0 : ℚ) * (r : ℚ) ^ 2 =
          (k : ℚ) * ((r : ℚ) / (m0 : ℚ)) * (r : ℚ) - (r : ℚ) * (r : ℚ) := by
        field_simp [(by linarith : (m0 : ℚ) ≠ 0)]
      linarith
    -- Subcase 2a(i): `m0 > k`.
    by_cases hgt : k < m0
    · have hd0_0 : d₀ = 0 := by
        by_contra hne
        have := (hd0_cond (Nat.pos_of_ne_zero hne)).2.1
        omega
      rw [hd0_0, Nat.cast_zero, sub_zero]
      have hgt_q : (k : ℚ) < (m0 : ℚ) := by exact_mod_cast hgt
      have hb1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith
      nlinarith
    -- Subcase 2a(ii): `m0 = k`.
    · by_cases heq_k : m0 = k
      · have hr_le_kk1 : (r : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := by
          have h1 := hr_le_mk ⟨0, by omega⟩
          have h1q : (r : ℚ) ≤ (m0 : ℚ) * ((k - 1 : ℕ) : ℚ) := by exact_mod_cast h1
          rw [heq_k, Nat.cast_sub (by omega), Nat.cast_one] at h1q
          exact h1q
        have hd0_le : (d₀ : ℚ) ≤ (k : ℚ) - 1 := by
          rw [heq_k, sub_self, zero_div, zero_mul, zero_add] at h5
          have h1 : (d₀ : ℚ) * ((k : ℚ) * ((k : ℚ) - 1)) ≤ ((k : ℚ) - 1) * ((k : ℚ) * ((k : ℚ) - 1)) := by
            have hk1nn : (0 : ℚ) ≤ (k : ℚ) - 1 := by linarith
            have hmul := mul_le_mul_of_nonneg_left hr_le_kk1 hk1nn
            linarith
          exact le_of_mul_le_mul_right h1 (by nlinarith : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1))
        rw [heq_k]
        have hb1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 2 := by nlinarith
        nlinarith
      -- Subcase 2a(iii): `m0 = k - 1`.
      · by_cases heq_km1 : m0 = k - 1
        · have hm0_eq : (m0 : ℚ) = (k : ℚ) - 1 := by
            rw [heq_km1, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hm0_eq] at h5 ⊢
          have hcoef : ((k : ℚ) - 1 - 1) * ((k : ℚ) - 1 - (k : ℚ) + 1) = 0 := by ring
          have h5' : (d₀ : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) ≤
              (r : ℚ) * (((k : ℚ) - 1) ^ 2 - (r : ℚ)) / ((k : ℚ) - 1) := by
            have hk1ne : (k : ℚ) - 1 ≠ 0 := by linarith
            have hid : ((k : ℚ) - ((k : ℚ) - 1)) / ((k : ℚ) - 1) * (r : ℚ) ^ 2 =
                (r : ℚ) ^ 2 / ((k : ℚ) - 1) := by ring
            have hid2 : ((k : ℚ) - 1) * (r : ℚ) - (r : ℚ) ^ 2 / ((k : ℚ) - 1) =
                (r : ℚ) * (((k : ℚ) - 1) ^ 2 - (r : ℚ)) / ((k : ℚ) - 1) := by
              field_simp [hk1ne]
            linarith
          have hr_div_le : (r : ℚ) * (((k : ℚ) - 1) ^ 2 - (r : ℚ)) / ((k : ℚ) - 1) ≤
              ((k : ℚ) - 1) * (((k : ℚ) - 1) ^ 2 - (r : ℚ)) := by
            have hdiff : (0 : ℚ) ≤ ((k : ℚ) - 1) ^ 2 - (r : ℚ) := by linarith [hm0_eq ▸ hr_le_sq]
            have hk1pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
            rw [div_le_iff₀ hk1pos]
            nlinarith [hm0_eq ▸ hr_le_sq]
          have hd0_le : (d₀ : ℚ) ≤ ((k : ℚ) - 1) ^ 2 - (r : ℚ) := by
            have hk2ge1 : (1 : ℚ) ≤ (k : ℚ) - 2 := by linarith
            have hk1pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
            have h1 : (d₀ : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) ≤
                ((k : ℚ) - 1) * (((k : ℚ) - 1) ^ 2 - (r : ℚ)) := le_trans h5' hr_div_le
            have h2 : (d₀ : ℚ) * ((k : ℚ) - 1) ≤ (d₀ : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
              have hnn : (0 : ℚ) ≤ (d₀ : ℚ) * ((k : ℚ) - 1) := mul_nonneg (Nat.cast_nonneg _) hk1pos.le
              nlinarith
            have h3 : (d₀ : ℚ) * ((k : ℚ) - 1) ≤ (((k : ℚ) - 1) ^ 2 - (r : ℚ)) * ((k : ℚ) - 1) := by linarith
            exact le_of_mul_le_mul_right h3 hk1pos
          have hge3 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) / 2 - 3 := by nlinarith
          nlinarith [hcoef, hm0_eq ▸ hr_le_sq]
        -- Subcase 2a(iv): `2 ≤ m0 ≤ k - 2` (so `k ≥ 4`).
        · exact phi_case2a_iv (by omega) hr hm0_ge2 (by omega) h5
  · -- Case 2b: `2 ≤ m0 ≤ m1 ≤ ...`, NOT all equal! Here `d₀ = 0`.
    have hd0_0 : d₀ = 0 := by
      by_contra hne
      exact hall (hd0_cond (Nat.pos_of_ne_zero hne)).1
    rw [hd0_0, Nat.cast_zero, sub_zero]
    by_cases hcase1 : k - 1 ≤ m0 ∨ m0 + 1 ≤ m1
    · exact phi_case2b_i hk m hm_mono hm0_ge2 hr_le_m01 hcase1
    · push Not at hcase1
      have hm0_le_m1 : m0 ≤ m1 := hm_mono (by rw [Fin.le_def]; dsimp; omega)
      rw [hd0_0, Nat.cast_zero, zero_mul, zero_div, add_zero] at hpair_ineq
      exact phi_case2b_ii (by omega) hr m hm_mono hm0_ge2 (by omega) (by omega) hr_le_m01 hall hpair_ineq

/-! ### 2. Combinatorial Proof of Lemma 4.1 on Simple Rank-3 Matroids -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two distinct points in a simple matroid span a unique line (rank-2 flat). -/
lemma unique_line_of_ne (N : FinMatroid α) (hS : N.IsSimple) {x y : α} (hne : x ≠ y) :
    N.IsFlat (N.cl {x, y}) ∧ N.rk (N.cl {x, y}) = 2 ∧
    ∀ L : Finset α, N.IsFlat L → N.rk L = 2 → x ∈ L → y ∈ L → L = N.cl {x, y} := by
  have hrk2 : N.rk {x, y} = 2 := by
    have hc : ({x, y} : Finset α).card = 2 := Finset.card_pair hne
    rw [hS _ (by omega), hc]
  refine ⟨N.isFlat_cl _, by rw [N.rk_cl, hrk2], fun L hL hLrk hx hy => ?_⟩
  have hsub : N.cl {x, y} ⊆ L :=
    N.cl_subset_of_isFlat hL (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  exact (N.eq_of_subset_of_rk_eq (N.isFlat_cl _) hsub (by rw [N.rk_cl, hrk2, hLrk])).symm

lemma card_inter_le_one_of_ne_lines (N : FinMatroid α) (hS : N.IsSimple)
    {L₁ L₂ : Finset α} (h1 : N.IsFlat L₁) (h2 : N.IsFlat L₂)
    (hr1 : N.rk L₁ = 2) (hr2 : N.rk L₂ = 2) (hne : L₁ ≠ L₂) :
    (L₁ ∩ L₂).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  have hu := N.unique_line_of_ne hS hxy
  have e1 := hu.2.2 L₁ h1 hr1 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  have e2 := hu.2.2 L₂ h2 hr2 (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  exact hne (e1.trans e2.symm)

lemma disjointLinePairs_eq_filter (N : FinMatroid α) :
    N.disjointLinePairs =
      (((N.flats.filter (fun L => N.rk L = 2)).powersetCard 2).filter
        (fun e => ∀ L₁ ∈ e, ∀ L₂ ∈ e, L₁ ≠ L₂ → Disjoint L₁ L₂)).card := by
  unfold disjointLinePairs
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  refine and_congr_right fun ⟨_, hcard⟩ => ?_
  obtain ⟨L₁, L₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  constructor
  · intro h A hA B hB hAB
    rw [Finset.disjoint_left]
    intro x hxA hxB
    apply h x
    intro L hL
    rcases Finset.mem_insert.mp hA with rfl | hA
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · exact (hAB rfl).elim
      · rw [Finset.mem_singleton.mp hB] at hxB
        rcases Finset.mem_insert.mp hL with rfl | hL
        · exact hxA
        · rw [Finset.mem_singleton.mp hL]; exact hxB
    · rw [Finset.mem_singleton.mp hA] at hxA
      rcases Finset.mem_insert.mp hB with rfl | hB
      · rcases Finset.mem_insert.mp hL with rfl | hL
        · exact hxB
        · rw [Finset.mem_singleton.mp hL]; exact hxA
      · rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB] at hAB; exact (hAB rfl).elim
  · intro h x hall
    have hd := h L₁ (Finset.mem_insert_self _ _) L₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
    exact Finset.disjoint_left.mp hd (hall L₁ (Finset.mem_insert_self _ _))
      (hall L₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- Exact counts for `U_{3, 4}`: `W₁ = 4`, `W₂ = 6`, `p₁ = 3`. -/
lemma rank3_u34_exact (N : FinMatroid α) (hcard : Fintype.card α = 4)
    (hrk : ∀ A : Finset α, N.rk A = min 3 A.card) :
    (N.flats.filter (fun P => N.rk P = 1)).card = 4 ∧
    (N.flats.filter (fun L => N.rk L = 2)).card = 6 ∧
    N.disjointLinePairs = 3 := by
  have hS : N.IsSimple := fun A hA => by rw [hrk A]; omega
  have hL1 : N.flats.filter (fun P => N.rk P = 1) = Finset.univ.powersetCard 1 := by
    ext P
    simp only [Finset.mem_filter, mem_flats_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, h1⟩; rw [hrk P] at h1; omega
    · intro hc
      refine ⟨fun x hx => ?_, by rw [hrk P, hc]; rfl⟩
      rw [hrk P, hrk (insert x P), Finset.card_insert_of_notMem hx, hc]; omega
  have hL2 : N.flats.filter (fun L => N.rk L = 2) = Finset.univ.powersetCard 2 := by
    ext L
    simp only [Finset.mem_filter, mem_flats_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩; rw [hrk L] at h2; omega
    · intro hc
      refine ⟨fun x hx => ?_, by rw [hrk L, hc]; rfl⟩
      rw [hrk L, hrk (insert x L), Finset.card_insert_of_notMem hx, hc]; omega
  have hW1 : (N.flats.filter (fun P => N.rk P = 1)).card = 4 := by
    rw [hL1, Finset.card_powersetCard, Finset.card_univ, hcard]; decide
  have hW2 : (N.flats.filter (fun L => N.rk L = 2)).card = 6 := by
    rw [hL2, Finset.card_powersetCard, Finset.card_univ, hcard]; decide
  have hp1 : N.disjointLinePairs = 3 := by
    rw [disjointLinePairs_eq_filter, hL2]
    -- Every 2-subset `L` has unique disjoint 2-subset `Lᶜ`, so `2 * p₁ = 6`.
    let pairs := ((Finset.univ : Finset α).powersetCard 2).powersetCard 2
    let D := pairs.filter (fun e => ∀ L₁ ∈ e, ∀ L₂ ∈ e, L₁ ≠ L₂ → Disjoint L₁ L₂)
    have h2D : 2 * D.card = 6 := by
      have hord : ((((Finset.univ : Finset α).powersetCard 2) ×ˢ
          ((Finset.univ : Finset α).powersetCard 2)).filter (fun p => Disjoint p.1 p.2)).card = 6 := by
        have hbij : ((((Finset.univ : Finset α).powersetCard 2) ×ˢ
            ((Finset.univ : Finset α).powersetCard 2)).filter (fun p => Disjoint p.1 p.2)).card =
            ((Finset.univ : Finset α).powersetCard 2).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
              Finset.subset_univ, true_and] at hp₁ hp₂
            have hc1 : p₁.2 = p₁.1ᶜ := by
              have hsub : p₁.2 ⊆ p₁.1ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hp₁.2
              have hcardc : p₁.1ᶜ.card = 2 := by
                have := Finset.card_compl_add_card p₁.1
                rw [hp₁.1.1, hcard] at this; omega
              exact Finset.eq_of_subset_of_card_le hsub (by omega)
            have hc2 : p₂.2 = p₂.1ᶜ := by
              have hsub : p₂.2 ⊆ p₂.1ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hp₂.2
              have hcardc : p₂.1ᶜ.card = 2 := by
                have := Finset.card_compl_add_card p₂.1
                rw [hp₂.1.1, hcard] at this; omega
              exact Finset.eq_of_subset_of_card_le hsub (by omega)
            exact Prod.ext heq (by rw [hc1, hc2, heq])
          · intro L hL
            have hLc : L.card = 2 := (Finset.mem_powersetCard.mp hL).2
            have hcc : Lᶜ.card = 2 := by
              have := Finset.card_compl_add_card L
              rw [hLc, hcard] at this; omega
            refine ⟨(L, Lᶜ), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
              Finset.subset_univ, true_and]
            exact ⟨⟨hLc, hcc⟩, disjoint_compl_right⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, hcard]; decide
      rw [← hord]
      -- Double-count ordered disjoint pairs vs unordered `D`: each `{L₁, L₂} ∈ D` gives 2 ordered pairs.
      have hfib : ((((Finset.univ : Finset α).powersetCard 2) ×ˢ
          ((Finset.univ : Finset α).powersetCard 2)).filter (fun p => Disjoint p.1 p.2)).card =
          ∑ e ∈ D, ((((Finset.univ : Finset α).powersetCard 2) ×ˢ
            ((Finset.univ : Finset α).powersetCard 2)).filter
            (fun p => Disjoint p.1 p.2 ∧ ({p.1, p.2} : Finset (Finset α)) = e)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨A, B⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, D, pairs,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hA, hB⟩, hdisj⟩
            have hne : A ≠ B := by
              intro h; subst h
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
              exact Finset.disjoint_left.mp hdisj hx hx
            refine ⟨{A, B}, ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩, ⟨hA, hB⟩, hdisj, rfl⟩
            · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
              · exact Finset.mem_powersetCard.mpr hA
              · rw [Finset.mem_singleton.mp hX]; exact Finset.mem_powersetCard.mpr hB
            · intro X hX Y hY hXY
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
              rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
              · exact (hXY rfl).elim
              · exact hdisj
              · exact hdisj.symm
              · exact (hXY rfl).elim
          · rintro ⟨_, _, ⟨hA, hB⟩, hdisj, _⟩
            exact ⟨⟨hA, hB⟩, hdisj⟩
        · intro e₁ _ e₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [hfib]
      have h2each : ∀ e ∈ D,
          ((((Finset.univ : Finset α).powersetCard 2) ×ˢ
            ((Finset.univ : Finset α).powersetCard 2)).filter
            (fun p => Disjoint p.1 p.2 ∧ ({p.1, p.2} : Finset (Finset α)) = e)).card = 2 := by
        intro e he
        simp only [D, pairs, Finset.mem_filter, Finset.mem_powersetCard] at he
        obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp he.1.2
        have hA : A ∈ (Finset.univ : Finset α).powersetCard 2 := he.1.1 (Finset.mem_insert_self _ _)
        have hB : B ∈ (Finset.univ : Finset α).powersetCard 2 :=
          he.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hd : Disjoint A B :=
          he.2 A (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hAB
        have hset : ((((Finset.univ : Finset α).powersetCard 2) ×ˢ
            ((Finset.univ : Finset α).powersetCard 2)).filter
            (fun p => Disjoint p.1 p.2 ∧ ({p.1, p.2} : Finset (Finset α)) = {A, B})) =
            {(A, B), (B, A)} := by
          ext ⟨X, Y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨_, _, hpair⟩
            have hX : X ∈ ({A, B} : Finset (Finset α)) := hpair ▸ Finset.mem_insert_self X {Y}
            have hY : Y ∈ ({A, B} : Finset (Finset α)) :=
              hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
            have hA' : A ∈ ({X, Y} : Finset (Finset α)) := hpair.symm ▸ Finset.mem_insert_self A {B}
            have hB' : B ∈ ({X, Y} : Finset (Finset α)) :=
              hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY hA' hB'
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · rcases hB' with h | h <;> exact (hAB h.symm).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · rcases hA' with h | h <;> exact (hAB h).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hA, hB⟩, hd, rfl⟩
            · exact ⟨⟨hB, hA⟩, hd.symm, Finset.pair_comm _ _⟩
        rw [hset, Finset.card_pair (fun h => hAB (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl h2each, Finset.sum_const, smul_eq_mul, mul_comm]
    change D.card = 3
    omega
  exact ⟨hW1, hW2, hp1⟩

/-- **Lemma 4.1 (`rank3_p1_ge_two_excess`):** For every simple rank-3 matroid `N ≇ U_{3, 4}`,
`2 * (W₂(N) - W₁(N)) ≤ p₁(N)`. -/
theorem rank3_p1_ge_two_excess_proof (N : FinMatroid α) (hS : N.IsSimple) (hr : N.rank = 3)
    (hnotU34 : ¬ (Fintype.card α = 4 ∧ ∀ A : Finset α, N.rk A = min 3 A.card)) :
    2 * ((N.flats.filter (fun L => N.rk L = 2)).card : ℤ) -
      2 * ((N.flats.filter (fun P => N.rk P = 1)).card : ℤ) ≤
      (N.disjointLinePairs : ℤ) := by
  have hbot : N.botFlat = ∅ := N.botFlat_eq_empty_of_isSimple hS
  let L2 := N.flats.filter (fun L => N.rk L = 2)
  have hL1_card : (N.flats.filter (fun P => N.rk P = 1)).card = Fintype.card α := by
    have heq : N.flats.filter (fun P => N.rk P = 1) = N.slice N.botFlat Finset.univ 1 := by
      ext P; simp only [Finset.mem_filter, mem_flats_iff, mem_slice_iff, hbot, N.rk_empty,
        zero_add, Finset.empty_subset, Finset.subset_univ, true_and]
    rw [heq, N.slice_one_eq_image_singleton_of_isSimple hS,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  rw [hL1_card]
  have hL2_eq_slice : L2 = N.slice N.botFlat Finset.univ 2 := by
    ext L; simp only [L2, Finset.mem_filter, mem_flats_iff, mem_slice_iff, hbot, N.rk_empty,
      zero_add, Finset.empty_subset, Finset.subset_univ, true_and]
  have hL2_ne : L2.Nonempty := by
    rw [hL2_eq_slice]
    exact N.exists_mem_slice N.isFlat_botFlat N.isFlat_univ (Finset.subset_univ _) 2
      (by rw [N.rk_botFlat]; change 2 ≤ N.rank - 0; omega)
  obtain ⟨L₀, hL₀, hL₀_max⟩ := Finset.exists_max_image L2 Finset.card hL2_ne
  have hL₀_flat : N.IsFlat L₀ := N.mem_flats_iff.mp (Finset.mem_filter.mp hL₀).1
  have hL₀_rk : N.rk L₀ = 2 := (Finset.mem_filter.mp hL₀).2
  set k : ℕ := L₀.card
  have hk_ge2 : 2 ≤ k := hL₀_rk ▸ N.rk_le_card L₀
  let R : Finset α := L₀ᶜ
  set r : ℕ := R.card
  have hkr : k + r = Fintype.card α := by
    have := Finset.card_compl_add_card L₀
    dsimp only [k, r, R]
    omega
  have hr_ge1 : 1 ≤ r := by
    by_contra h0
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
    have hL0u : L₀ = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; exact Finset.notMem_empty x (hR0 ▸ Finset.mem_compl.mpr hx)
    have : N.rank = 2 := by unfold rank; rw [← hL0u, hL₀_rk]
    omega
  -- Boundary Case 1: `r = 1` (near-pencil, `b ≤ n`).
  by_cases hr1 : r = 1
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hr1
    have hsub_L2 : L2.erase L₀ ⊆ L₀.image (fun p => ({p, x₀} : Finset α)) := by
      intro L hL
      rw [Finset.mem_erase, Finset.mem_filter, mem_flats_iff] at hL
      have hne_sub : ¬ (L ⊆ L₀) := fun hsub =>
        hL.1 (N.eq_of_subset_of_rk_eq hL.2.1 hsub (by omega))
      obtain ⟨y, hyL, hyL0⟩ := Finset.not_subset.mp hne_sub
      have hyx0 : y = x₀ := Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_compl.mpr hyL0)
      subst hyx0
      have hLcard2 : 2 ≤ L.card := hL.2.2 ▸ N.rk_le_card L
      obtain ⟨p, hpL, hpx0⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) y
      have hpL0 : p ∈ L₀ := by
        by_contra hpnot
        exact hpx0 (Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_compl.mpr hpnot))
      have hLeq : L = {p, y} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hzL
          by_cases hzL0 : z ∈ L₀
          · left
            by_contra hzp
            have hle1 := N.card_inter_le_one_of_ne_lines hS hL.2.1 hL₀_flat hL.2.2 hL₀_rk hL.1
            have h2 : 2 ≤ (L ∩ L₀).card := by
              have hsub2 : ({p, z} : Finset α) ⊆ L ∩ L₀ := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact Finset.mem_inter.mpr ⟨hpL, hpL0⟩
                · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hzL, hzL0⟩
              have := Finset.card_le_card hsub2
              rwa [Finset.card_pair (Ne.symm hzp)] at this
            omega
          · exact Or.inr (Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_compl.mpr hzL0))
        · rintro (rfl | rfl)
          · exact hpL
          · exact hyL
      exact Finset.mem_image.mpr ⟨p, hpL0, hLeq.symm⟩
    have hcard_le : L2.card ≤ Fintype.card α := by
      have h1 := Finset.card_le_card hsub_L2
      have h2 := Finset.card_image_le (s := L₀) (f := fun p => ({p, x₀} : Finset α))
      rw [Finset.card_erase_of_mem hL₀] at h1
      have hpos : 1 ≤ L2.card := Finset.card_pos.mpr ⟨L₀, hL₀⟩
      omega
    change 2 * (L2.card : ℤ) - 2 * (Fintype.card α : ℤ) ≤ (N.disjointLinePairs : ℤ)
    omega
  -- Boundary Case 2: `k = 2` (uniform `U_{3, n}`).
  by_cases hk2 : k = 2
  · have hL2_all : L2 = Finset.univ.powersetCard 2 := by
      ext L
      simp only [L2, Finset.mem_filter, mem_flats_iff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hL, hrk⟩
        have h1 : 2 ≤ L.card := hrk ▸ N.rk_le_card L
        have h2 : L.card ≤ 2 := by
          have := hL₀_max L (Finset.mem_filter.mpr ⟨N.mem_flats_iff.mpr hL, hrk⟩)
          omega
        omega
      · intro hc
        obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hc
        have hu := N.unique_line_of_ne hS hne
        have hcl_mem : N.cl {x, y} ∈ L2 :=
          Finset.mem_filter.mpr ⟨N.mem_flats_iff.mpr hu.1, hu.2.1⟩
        have hcl_le : (N.cl {x, y}).card ≤ 2 := by
          have := hL₀_max _ hcl_mem; omega
        have hsub : ({x, y} : Finset α) ⊆ N.cl {x, y} := N.subset_cl _
        have heq : ({x, y} : Finset α) = N.cl {x, y} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hcl_le)
        rw [heq]; exact ⟨hu.1, hu.2.1⟩
    have hcard_ge3 : 3 ≤ Fintype.card α := by omega
    by_cases hn3 : Fintype.card α = 3
    · have hL2_c : L2.card = 3 := by
        rw [hL2_all, Finset.card_powersetCard, Finset.card_univ, hn3]; decide
      omega
    by_cases hn4 : Fintype.card α = 4
    · exfalso
      apply hnotU34
      refine ⟨hn4, fun A => ?_⟩
      by_cases hA2 : A.card ≤ 2
      · rw [hS A hA2]; omega
      · have hA3 : 3 ≤ A.card := by omega
        have hle3 : N.rk A ≤ 3 := hr ▸ N.rk_mono (Finset.subset_univ A)
        have hge3 : 3 ≤ N.rk A := by
          by_contra hlt
          have hrk2 : N.rk A = 2 := by
            obtain ⟨S, hSA, hS2⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.card by omega)
            have := N.rk_mono hSA; rw [hS S (by omega), hS2] at this; omega
          have hcl_mem : N.cl A ∈ L2 :=
            Finset.mem_filter.mpr ⟨N.mem_flats_iff.mpr (N.isFlat_cl A), by rw [N.rk_cl, hrk2]⟩
          have hcl_c : (N.cl A).card = 2 := (Finset.mem_powersetCard.mp (hL2_all ▸ hcl_mem)).2
          have := Finset.card_le_card (N.subset_cl A)
          omega
        omega
    -- `n ≥ 5`: count disjoint 2-subsets `2 * p₁ = C(n, 2) * C(n - 2, 2)`.
    have hn5 : 5 ≤ Fintype.card α := by omega
    set n := Fintype.card α
    have hL2_c : L2.card = Nat.choose n 2 := by
      rw [hL2_all, Finset.card_powersetCard, Finset.card_univ]
    have h2p1 : 2 * N.disjointLinePairs = Nat.choose n 2 * Nat.choose (n - 2) 2 := by
      rw [disjointLinePairs_eq_filter]
      change 2 * ((L2.powersetCard 2).filter (fun e => ∀ L₁ ∈ e, ∀ L₂ ∈ e, L₁ ≠ L₂ → Disjoint L₁ L₂)).card = _
      rw [hL2_all]
      let Lset := (Finset.univ : Finset α).powersetCard 2
      let D := (Lset.powersetCard 2).filter (fun e => ∀ A ∈ e, ∀ B ∈ e, A ≠ B → Disjoint A B)
      have hord : ((Lset ×ˢ Lset).filter (fun p => Disjoint p.1 p.2)).card =
          Nat.choose n 2 * Nat.choose (n - 2) 2 := by
        rw [Finset.card_filter, Finset.sum_product]
        have hinner : ∀ A ∈ Lset, (∑ B ∈ Lset, if Disjoint A B then 1 else 0) = Nat.choose (n - 2) 2 := by
          intro A hA
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfilt : Lset.filter (fun B => Disjoint A B) = Aᶜ.powersetCard 2 := by
            ext B
            simp only [Lset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact ⟨fun ⟨h2, hd⟩ => ⟨Finset.subset_compl_iff_disjoint_left.mpr hd, h2⟩,
              fun ⟨hsub, h2⟩ => ⟨h2, Finset.subset_compl_iff_disjoint_left.mp hsub⟩⟩
          rw [hfilt, Finset.card_powersetCard]
          have hAc : Aᶜ.card = n - 2 := by
            have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
            have := Finset.card_compl_add_card A; omega
          rw [hAc]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
          Finset.card_univ]
      rw [← hord]
      have hfib : ((Lset ×ˢ Lset).filter (fun p => Disjoint p.1 p.2)).card =
          ∑ e ∈ D, ((Lset ×ˢ Lset).filter (fun p => Disjoint p.1 p.2 ∧ ({p.1, p.2} : Finset (Finset α)) = e)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨A, B⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, D, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hA, hB⟩, hd⟩
            have hne : A ≠ B := by
              intro h; subst h
              have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
              exact Finset.disjoint_left.mp hd hx hx
            refine ⟨{A, B}, ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩, ⟨hA, hB⟩, hd, rfl⟩
            · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
              · exact hA
              · rwa [Finset.mem_singleton.mp hX]
            · intro X hX Y hY hXY
              simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
              rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
              · exact (hXY rfl).elim
              · exact hd
              · exact hd.symm
              · exact (hXY rfl).elim
          · rintro ⟨_, _, ⟨hA, hB⟩, hd, _⟩; exact ⟨⟨hA, hB⟩, hd⟩
        · intro e₁ _ e₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [hfib]
      have h2each : ∀ e ∈ D,
          ((Lset ×ˢ Lset).filter (fun p => Disjoint p.1 p.2 ∧ ({p.1, p.2} : Finset (Finset α)) = e)).card = 2 := by
        intro e he
        simp only [D, Finset.mem_filter, Finset.mem_powersetCard] at he
        obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp he.1.2
        have hA := he.1.1 (Finset.mem_insert_self _ _)
        have hB := he.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hd := he.2 A (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hAB
        have hset : (Lset ×ˢ Lset).filter (fun p => Disjoint p.1 p.2 ∧ ({p.1, p.2} : Finset (Finset α)) = {A, B}) =
            {(A, B), (B, A)} := by
          ext ⟨X, Y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, _, hp⟩
            have hX : X ∈ ({A, B} : Finset (Finset α)) := hp ▸ Finset.mem_insert_self _ _
            have hY : Y ∈ ({A, B} : Finset (Finset α)) := hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hA' : A ∈ ({X, Y} : Finset (Finset α)) := hp.symm ▸ Finset.mem_insert_self _ _
            have hB' : B ∈ ({X, Y} : Finset (Finset α)) := hp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY hA' hB'
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · rcases hB' with h | h <;> exact (hAB h.symm).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · rcases hA' with h | h <;> exact (hAB h).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hA, hB⟩, hd, rfl⟩
            · exact ⟨⟨hB, hA⟩, hd.symm, Finset.pair_comm _ _⟩
        rw [hset, Finset.card_pair (fun h => hAB (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl h2each, Finset.sum_const, smul_eq_mul, mul_comm]
    have hch1 : 2 * Nat.choose n 2 = n * (n - 1) := two_mul_choose_two n
    have hch2 : 2 * Nat.choose (n - 2) 2 = (n - 2) * (n - 3) := by
      have h := two_mul_choose_two (n - 2)
      rwa [show n - 2 - 1 = n - 3 by omega] at h
    have h8p1 : 8 * N.disjointLinePairs = n * (n - 1) * ((n - 2) * (n - 3)) := by
      calc 8 * N.disjointLinePairs = (2 * Nat.choose n 2) * (2 * Nat.choose (n - 2) 2) := by
            linarith [h2p1]
        _ = n * (n - 1) * ((n - 2) * (n - 3)) := by rw [hch1, hch2]
    have hge8 : 8 * (2 * (L2.card : ℤ) - 2 * (n : ℤ)) ≤ 8 * (N.disjointLinePairs : ℤ) := by
      have h8L : (2 * L2.card : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        have : (2 * L2.card : ℕ) = n * (n - 1) := by rw [hL2_c, hch1]
        have hz : ((2 * L2.card : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast this
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_ofNat, Nat.cast_one] at hz
        exact hz
      have h8p : (8 * N.disjointLinePairs : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((n : ℤ) - 3)) := by
        have hz : ((8 * N.disjointLinePairs : ℕ) : ℤ) = ((n * (n - 1) * ((n - 2) * (n - 3)) : ℕ) : ℤ) := by
          exact_mod_cast h8p1
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat, Nat.cast_one] at hz
        exact hz
      have hn5z : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn5
      have h12 : (12 : ℤ) ≤ ((n : ℤ) - 1) * ((n : ℤ) - 2) := by nlinarith
      have hprod : (8 : ℤ) * ((n : ℤ) * ((n : ℤ) - 3)) ≤ (n : ℤ) * ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((n : ℤ) - 3)) := by
        nlinarith
      linarith
    linarith
  -- Main Regime: `k ≥ 3` and `r ≥ 2`!
  have hk3 : 3 ≤ k := by omega
  have hr2 : 2 ≤ r := by omega
  let Aset := (L2.erase L₀).filter (fun L => (L ∩ L₀).Nonempty)
  let Dset := (L2.erase L₀).filter (fun L => Disjoint L L₀)
  let Ap (p : α) : Finset (Finset α) := Aset.filter (fun L => p ∈ L)
  -- Basic properties of `Aset`, `Dset`, `Ap`.
  have hAD_union : Aset ∪ Dset = L2.erase L₀ := by
    ext L; simp only [Aset, Dset, Finset.mem_union, Finset.mem_filter, Finset.disjoint_iff_inter_eq_empty,
      Finset.nonempty_iff_ne_empty]
    tauto
  have hAD_disj : Disjoint Aset Dset := by
    refine Finset.disjoint_left.mpr fun L h1 h2 => ?_
    have hne := (Finset.mem_filter.mp h1).2
    have hd := (Finset.mem_filter.mp h2).2
    exact hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
  have hAp_disj : ∀ p₁ ∈ L₀, ∀ p₂ ∈ L₀, p₁ ≠ p₂ → Disjoint (Ap p₁) (Ap p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun L hL1 hL2 => ?_
    have hL := Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL1).1).1
    have hLflat := N.mem_flats_iff.mp (Finset.mem_filter.mp hL.2).1
    have hLrk := (Finset.mem_filter.mp hL.2).2
    have hle1 := N.card_inter_le_one_of_ne_lines hS hLflat hL₀_flat hLrk hL₀_rk hL.1
    have hsub : ({p₁, p₂} : Finset α) ⊆ L ∩ L₀ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hL1).2, hp₁⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hL2).2, hp₂⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc; omega
  have hAset_biUnion : L₀.biUnion Ap = Aset := by
    ext L
    simp only [Finset.mem_biUnion, Ap, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hLA, _⟩; exact hLA
    · intro hLA
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hLA).2
      exact ⟨p, (Finset.mem_inter.mp hp).2, hLA, (Finset.mem_inter.mp hp).1⟩
  have hAp_part_R : ∀ p ∈ L₀,
      (∀ L ∈ Ap p, (L.erase p).Nonempty ∧ L.erase p ⊆ R ∧ (L.erase p).card ≤ k - 1) ∧
      (∀ x ∈ R, ∃! L ∈ Ap p, x ∈ L) := by
    intro p hp
    constructor
    · intro L hL
      have hLA := (Finset.mem_filter.mp hL).1
      have hpL := (Finset.mem_filter.mp hL).2
      have hLe := Finset.mem_erase.mp (Finset.mem_filter.mp hLA).1
      have hLflat := N.mem_flats_iff.mp (Finset.mem_filter.mp hLe.2).1
      have hLrk := (Finset.mem_filter.mp hLe.2).2
      have hLcard2 : 2 ≤ L.card := hLrk ▸ N.rk_le_card L
      have hLcardk : L.card ≤ k := hL₀_max L hLe.2
      have hne_er : (L.erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hpL]; omega)
      have hsubR : L.erase p ⊆ R := by
        intro x hx
        rw [Finset.mem_erase] at hx
        simp only [R, Finset.mem_compl]
        intro hxL0
        have hle1 := N.card_inter_le_one_of_ne_lines hS hLflat hL₀_flat hLrk hL₀_rk hLe.1
        have hsub2 : ({p, x} : Finset α) ⊆ L ∩ L₀ := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_inter.mpr ⟨hpL, hp⟩
          · rw [Finset.mem_singleton.mp hy]; exact Finset.mem_inter.mpr ⟨hx.2, hxL0⟩
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hx.1.symm] at hc; omega
      exact ⟨hne_er, hsubR, by rw [Finset.card_erase_of_mem hpL]; omega⟩
    · intro x hxR
      have hxL0 : x ∉ L₀ := Finset.mem_compl.mp hxR
      have hne : p ≠ x := fun h => hxL0 (h ▸ hp)
      have hu := N.unique_line_of_ne hS hne
      have hcl_mem : N.cl {p, x} ∈ Ap p := by
        have hL2m : N.cl {p, x} ∈ L2 := Finset.mem_filter.mpr ⟨N.mem_flats_iff.mpr hu.1, hu.2.1⟩
        have hne0 : N.cl {p, x} ≠ L₀ := fun heq => hxL0 (heq ▸ N.subset_cl _ (by simp))
        have hpcl : p ∈ N.cl {p, x} := N.subset_cl _ (by simp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne0, hL2m⟩, ⟨p, Finset.mem_inter.mpr ⟨hpcl, hp⟩⟩⟩, hpcl⟩
      refine ⟨N.cl {p, x}, ⟨hcl_mem, N.subset_cl _ (by simp)⟩, fun L ⟨hLA, hxL⟩ => ?_⟩
      have hLe := Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hLA).1).1
      exact hu.2.2 L (N.mem_flats_iff.mp (Finset.mem_filter.mp hLe.2).1)
        (Finset.mem_filter.mp hLe.2).2 (Finset.mem_filter.mp hLA).2 hxL
  -- Sort the `k` points of `L₀` into `v : Fin k → α` by ascending `m i := (Ap (v i)).card`.
  let e0 : Fin k ≃ {p : α // p ∈ L₀} := (Fintype.equivFinOfCardEq (Fintype.card_coe L₀)).symm
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i : Fin k => (Ap (e0 i).1).card)
  let v : Fin k → α := fun i => (e0 (σ i)).1
  let m : Fin k → ℕ := fun i => (Ap (v i)).card
  have hv_mem : ∀ i : Fin k, v i ∈ L₀ := fun i => (e0 (σ i)).2
  have hv_inj : Function.Injective v := fun i j h => σ.injective (e0.injective (Subtype.ext h))
  have hv_img : (Finset.univ : Finset (Fin k)).image v = L₀ := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hv_mem i
    · intro hp; exact ⟨σ.symm (e0.symm ⟨p, hp⟩), by simp [v]⟩
  have hm_mono : Monotone m := Tuple.monotone_sort (fun i : Fin k => (Ap (e0 i).1).card)
  -- Bounds `1 ≤ m i ≤ r ≤ m i * (k - 1)` from partitioning `R`.
  have hR_sum : ∀ i : Fin k, ∑ L ∈ Ap (v i), (L.erase (v i)).card = r := by
    intro i
    have hbi : (Ap (v i)).biUnion (fun L => L.erase (v i)) = R := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨L, hL, hne, hxL⟩
        exact ((hAp_part_R (v i) (hv_mem i)).1 L hL).2.1 (Finset.mem_erase.mpr ⟨hne, hxL⟩)
      · intro hxR
        obtain ⟨L, ⟨hL, hxL⟩, _⟩ := (hAp_part_R (v i) (hv_mem i)).2 x hxR
        have hne : x ≠ v i := fun h => (Finset.mem_compl.mp hxR) (h ▸ hv_mem i)
        exact ⟨L, hL, hne, hxL⟩
    have hdisj : Set.PairwiseDisjoint (Ap (v i) : Set (Finset α)) (fun L => L.erase (v i)) := by
      intro L₁ hL₁ L₂ hL₂ hne
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have hxR := ((hAp_part_R (v i) (hv_mem i)).1 L₁ hL₁).2.1 hx1
      obtain ⟨_, _, huniq⟩ := (hAp_part_R (v i) (hv_mem i)).2 x hxR
      exact hne ((huniq L₁ ⟨hL₁, (Finset.mem_erase.mp hx1).2⟩).trans
        (huniq L₂ ⟨hL₂, (Finset.mem_erase.mp hx2).2⟩).symm)
    rw [← Finset.card_biUnion hdisj, hbi]
  have hm_pos : ∀ i : Fin k, 1 ≤ m i := fun i => by
    dsimp only [m]
    by_contra h0
    have hemp : Ap (v i) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hr0 := hR_sum i; rw [hemp, Finset.sum_empty] at hr0; omega
  have hm_le_r : ∀ i : Fin k, m i ≤ r := fun i => by
    dsimp only [m]
    have h := hR_sum i
    have hge : ∑ _L ∈ Ap (v i), 1 ≤ ∑ L ∈ Ap (v i), (L.erase (v i)).card :=
      Finset.sum_le_sum fun L hL => Finset.card_pos.mpr ((hAp_part_R (v i) (hv_mem i)).1 L hL).1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hge
    omega
  have hr_le_mk : ∀ i : Fin k, r ≤ m i * (k - 1) := fun i => by
    dsimp only [m]
    have h := hR_sum i
    have hle : ∑ L ∈ Ap (v i), (L.erase (v i)).card ≤ ∑ _L ∈ Ap (v i), (k - 1) :=
      Finset.sum_le_sum fun L hL => ((hAp_part_R (v i) (hv_mem i)).1 L hL).2.2
    simp only [Finset.sum_const, smul_eq_mul] at hle
    omega
  -- Exact count of disjoint pairs in `Ap (v i) ×ˢ Ap (v j)` (`i < j`): `m i * m j - r`!
  have hAA_pair_card : ∀ (i j : Fin k), i < j →
      r ≤ m i * m j ∧
      ((Ap (v i) ×ˢ Ap (v j)).filter (fun p => Disjoint p.1 p.2)).card + r = m i * m j := by
    intro i j hij
    have hne : v i ≠ v j := fun h => hij.ne (hv_inj h)
    have hnon : ((Ap (v i) ×ˢ Ap (v j)).filter (fun p => ¬ Disjoint p.1 p.2)).card = r := by
      refine Finset.card_bij (fun p hp => (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2).choose) ?_ ?_ ?_
      · intro p hp
        have hnd := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
        have hmem := hnd.choose_spec
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hnoti : hnd.choose ≠ v i := by
          intro heq
          have hv2 : v i ∈ p.2 := heq ▸ hmem.2
          have hdisj := hAp_disj (v i) (hv_mem i) (v j) (hv_mem j) hne
          have hLA2 := (Finset.mem_filter.mp hp2).1
          exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hLA2, hv2⟩) hp2
        exact ((hAp_part_R (v i) (hv_mem i)).1 p.1 hp1).2.1 (Finset.mem_erase.mpr ⟨hnoti, hmem.1⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        have hnd1 := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp₁).2
        have hnd2 := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp₂).2
        have hxR : hnd1.choose ∈ R := by
          have hnoti : hnd1.choose ≠ v i := by
            intro heq'
            have hp2' := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
            have hv2 : v i ∈ p₁.2 := heq' ▸ hnd1.choose_spec.2
            exact Finset.disjoint_left.mp (hAp_disj (v i) (hv_mem i) (v j) (hv_mem j) hne)
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp2').1, hv2⟩) hp2'
          exact ((hAp_part_R (v i) (hv_mem i)).1 p₁.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2.1
            (Finset.mem_erase.mpr ⟨hnoti, hnd1.choose_spec.1⟩)
        obtain ⟨_, _, hu1⟩ := (hAp_part_R (v i) (hv_mem i)).2 hnd1.choose hxR
        obtain ⟨_, _, hu2⟩ := (hAp_part_R (v j) (hv_mem j)).2 hnd1.choose hxR
        have e1 := (hu1 p₁.1 ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1, hnd1.choose_spec.1⟩).trans
          (hu1 p₂.1 ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1, heq ▸ hnd2.choose_spec.1⟩).symm
        have e2 := (hu2 p₁.2 ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2, hnd1.choose_spec.2⟩).trans
          (hu2 p₂.2 ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2, heq ▸ hnd2.choose_spec.2⟩).symm
        exact Prod.ext e1 e2
      · intro x hxR
        obtain ⟨L₁, ⟨hL₁, hx1⟩, _⟩ := (hAp_part_R (v i) (hv_mem i)).2 x hxR
        obtain ⟨L₂, ⟨hL₂, hx2⟩, _⟩ := (hAp_part_R (v j) (hv_mem j)).2 x hxR
        have hnd : ¬ Disjoint L₁ L₂ := Finset.not_disjoint_iff.mpr ⟨x, hx1, hx2⟩
        have hmem : (L₁, L₂) ∈ (Ap (v i) ×ˢ Ap (v j)).filter (fun p => ¬ Disjoint p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL₁, hL₂⟩, hnd⟩
        refine ⟨(L₁, L₂), hmem, ?_⟩
        set y := (Finset.not_disjoint_iff.mp hnd).choose
        have hy := (Finset.not_disjoint_iff.mp hnd).choose_spec
        by_contra hyx
        have hL1e := Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₁).1).1
        have hL2e := Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₂).1).1
        have hneL : L₁ ≠ L₂ := fun h =>
          Finset.disjoint_left.mp (hAp_disj (v i) (hv_mem i) (v j) (hv_mem j) hne) hL₁ (h ▸ hL₂)
        have hle1 := N.card_inter_le_one_of_ne_lines hS
          (N.mem_flats_iff.mp (Finset.mem_filter.mp hL1e.2).1)
          (N.mem_flats_iff.mp (Finset.mem_filter.mp hL2e.2).1)
          (Finset.mem_filter.mp hL1e.2).2 (Finset.mem_filter.mp hL2e.2).2 hneL
        have hsub2 : ({y, x} : Finset α) ⊆ L₁ ∩ L₂ := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr hy
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hyx] at hc; omega
    have hsum : ((Ap (v i) ×ˢ Ap (v j)).filter (fun p => Disjoint p.1 p.2)).card +
        ((Ap (v i) ×ˢ Ap (v j)).filter (fun p => ¬ Disjoint p.1 p.2)).card =
        (Ap (v i) ×ˢ Ap (v j)).card := by
      have h := Finset.sum_filter_add_sum_filter_not (Ap (v i) ×ˢ Ap (v j))
        (fun p => Disjoint p.1 p.2) (fun _ => 1)
      simpa using h
    rw [hnon, Finset.card_product] at hsum
    change ((Ap (v i) ×ˢ Ap (v j)).filter (fun p => Disjoint p.1 p.2)).card + r = m i * m j at hsum
    exact ⟨by omega, hsum⟩
  have hr_le_m01 : r ≤ m ⟨0, by omega⟩ * m ⟨1, by omega⟩ :=
    (hAA_pair_card ⟨0, by omega⟩ ⟨1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)).1
  -- Exact count of disjoint pairs in `Ap (v i)` for a given `M ∈ Dset`: `m i - M.card`!
  have hAD_card : ∀ M ∈ Dset, ∀ i : Fin k,
      M.card ≤ m i ∧ (Ap (v i) |>.filter (fun L => Disjoint L M)).card + M.card = m i := by
    intro M hM i
    have hMe := Finset.mem_erase.mp (Finset.mem_filter.mp hM).1
    have hMflat := N.mem_flats_iff.mp (Finset.mem_filter.mp hMe.2).1
    have hMrk := (Finset.mem_filter.mp hMe.2).2
    have hMsubR : M ⊆ R := Finset.subset_compl_iff_disjoint_left.mpr (Finset.mem_filter.mp hM).2.symm
    have hmeet : (Ap (v i) |>.filter (fun L => ¬ Disjoint L M)).card = M.card := by
      refine Finset.card_bij (fun L hL => (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hL).2).choose) ?_ ?_ ?_
      · intro L hL; exact (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hL).2).choose_spec.2
      · intro L₁ hL₁ L₂ hL₂ heq
        have hnd1 := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hL₁).2
        have hnd2 := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hL₂).2
        obtain ⟨_, _, hu⟩ := (hAp_part_R (v i) (hv_mem i)).2 hnd1.choose (hMsubR hnd1.choose_spec.2)
        exact (hu L₁ ⟨(Finset.mem_filter.mp hL₁).1, hnd1.choose_spec.1⟩).trans
          (hu L₂ ⟨(Finset.mem_filter.mp hL₂).1, heq ▸ hnd2.choose_spec.1⟩).symm
      · intro x hxM
        obtain ⟨L, ⟨hL, hxL⟩, _⟩ := (hAp_part_R (v i) (hv_mem i)).2 x (hMsubR hxM)
        have hnd : ¬ Disjoint L M := Finset.not_disjoint_iff.mpr ⟨x, hxL, hxM⟩
        refine ⟨L, Finset.mem_filter.mpr ⟨hL, hnd⟩, ?_⟩
        set y := (Finset.not_disjoint_iff.mp hnd).choose
        have hy := (Finset.not_disjoint_iff.mp hnd).choose_spec
        by_contra hyx
        have hLe := Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
        have hneLM : L ≠ M := fun h => Finset.disjoint_left.mp hAD_disj (Finset.mem_filter.mp hL).1 (h ▸ hM)
        have hle1 := N.card_inter_le_one_of_ne_lines hS
          (N.mem_flats_iff.mp (Finset.mem_filter.mp hLe.2).1) hMflat
          (Finset.mem_filter.mp hLe.2).2 hMrk hneLM
        have hsub2 : ({y, x} : Finset α) ⊆ L ∩ M := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr hy
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hxL, hxM⟩
        have hc := Finset.card_le_card hsub2
        rw [Finset.card_pair hyx] at hc; omega
    have hsum : ((Ap (v i)).filter (fun L => Disjoint L M)).card +
        ((Ap (v i)).filter (fun L => ¬ Disjoint L M)).card = (Ap (v i)).card := by
      have h := Finset.sum_filter_add_sum_filter_not (Ap (v i)) (fun L => Disjoint L M) (fun _ => 1)
      simpa using h
    rw [hmeet] at hsum
    change ((Ap (v i)).filter (fun L => Disjoint L M)).card + M.card = m i at hsum
    exact ⟨by omega, hsum⟩
  -- Define `D0` and prove `hd0_cond`.
  let D0 := Dset.filter (fun M => ∀ i : Fin k, M.card = m i)
  have hd0_cond : 0 < D0.card →
      (∀ i, m i = m ⟨0, by omega⟩) ∧ m ⟨0, by omega⟩ ≤ k ∧ 2 ≤ m ⟨0, by omega⟩ := by
    intro hpos
    obtain ⟨M, hM⟩ := Finset.card_pos.mp hpos
    have hMD := (Finset.mem_filter.mp hM).1
    have hMeq := (Finset.mem_filter.mp hM).2
    have hMe := Finset.mem_erase.mp (Finset.mem_filter.mp hMD).1
    have hMrk := (Finset.mem_filter.mp hMe.2).2
    refine ⟨fun i => (hMeq i).symm.trans (hMeq ⟨0, by omega⟩), ?_, ?_⟩
    · rw [← hMeq ⟨0, by omega⟩]; exact hL₀_max M hMe.2
    · rw [← hMeq ⟨0, by omega⟩]; exact hMrk ▸ N.rk_le_card M
  -- Lower bound `p₁` by the three disjoint families `{L₀, M}`, `{A₁, A₂} ⊆ Aset`, `{A, M}` (`A ∈ Aset, M ∈ Dset`)!
  let pairs := (L2.powersetCard 2).filter (fun e => ∀ A ∈ e, ∀ B ∈ e, A ≠ B → Disjoint A B)
  let P_L0D := Dset.image (fun M => ({L₀, M} : Finset (Finset α)))
  let P_AA := (Finset.univ : Finset (Fin k)).biUnion fun i =>
    (Finset.univ.filter (fun j : Fin k => i < j)).biUnion fun j =>
      ((Ap (v i) ×ˢ Ap (v j)).filter (fun p => Disjoint p.1 p.2)).image
        (fun p => ({p.1, p.2} : Finset (Finset α)))
  let P_AD := Dset.biUnion fun M => (Finset.univ : Finset (Fin k)).biUnion fun i =>
    ((Ap (v i)).filter (fun L => Disjoint L M)).image (fun L => ({L, M} : Finset (Finset α)))
  have hsub_L0D : P_L0D ⊆ pairs := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨M, hM, rfl⟩
    have hMe := Finset.mem_erase.mp (Finset.mem_filter.mp hM).1
    have hdisj := (Finset.mem_filter.mp hM).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hMe.1.symm⟩, ?_⟩
    · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hL₀
      · rw [Finset.mem_singleton.mp hX]; exact hMe.2
    · intro A hA B hB hAB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hAB rfl).elim
      · exact hdisj.symm
      · exact hdisj
      · exact (hAB rfl).elim
  have hsub_AA : P_AA ⊆ pairs := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, he⟩
    rcases Finset.mem_biUnion.mp he with ⟨j, hj, he⟩
    rcases Finset.mem_image.mp he with ⟨⟨A, B⟩, hp, rfl⟩
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hA := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hB := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hd := (Finset.mem_filter.mp hp).2
    have hne : A ≠ B := fun h => Finset.disjoint_left.mp
      (hAp_disj (v i) (hv_mem i) (v j) (hv_mem j) (fun he => hij.ne (hv_inj he))) hA (h ▸ hB)
    have hAL2 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2
    have hBL2 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hAL2
      · rwa [Finset.mem_singleton.mp hX]
    · intro X hX Y hY hXY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hXY rfl).elim
  have hsub_AD : P_AD ⊆ pairs := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨M, hM, he⟩
    rcases Finset.mem_biUnion.mp he with ⟨i, _, he⟩
    rcases Finset.mem_image.mp he with ⟨A, hA, rfl⟩
    have hApA := (Finset.mem_filter.mp hA).1
    have hd := (Finset.mem_filter.mp hA).2
    have hne : A ≠ M := fun h => Finset.disjoint_left.mp hAD_disj (Finset.mem_filter.mp hApA).1 (h ▸ hM)
    have hAL2 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hApA).1).1).2
    have hML2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hM).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hAL2
      · rwa [Finset.mem_singleton.mp hX]
    · intro X hX Y hY hXY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hXY rfl).elim
  -- Mutual disjointness of `P_L0D`, `P_AA`, `P_AD`!
  have hdisj_12 : Disjoint P_L0D P_AA := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨M, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨i, _, h2⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨j, _, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨A, B⟩, hp, heq⟩
    have hL0in : L₀ ∈ ({A, B} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self L₀ {M}
    rcases Finset.mem_insert.mp hL0in with h | h
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).1).1 h.symm
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1).1).1 (Finset.mem_singleton.mp h).symm
  have hdisj_13 : Disjoint P_L0D P_AD := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨M₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨M₂, hM₂, h2⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨i, _, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨A, hA, heq⟩
    have hL0in : L₀ ∈ ({A, M₂} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self L₀ {M₁}
    rcases Finset.mem_insert.mp hL0in with h | h
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hA).1).1).1).1 h.symm
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hM₂).1).1 (Finset.mem_singleton.mp h).symm
  have hdisj_23 : Disjoint P_AA P_AD := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rcases Finset.mem_biUnion.mp h1 with ⟨i, _, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨j, _, h1⟩
    rcases Finset.mem_image.mp h1 with ⟨⟨A, B⟩, hp, heq1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨M, hM, h2⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨l, _, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨C, _, heq2⟩
    have hMin : M ∈ ({A, B} : Finset (Finset α)) :=
      (heq1.trans heq2.symm) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self M)
    rcases Finset.mem_insert.mp hMin with h | h
    · exact Finset.disjoint_left.mp hAD_disj
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1 (h ▸ hM)
    · exact Finset.disjoint_left.mp hAD_disj
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
        ((Finset.mem_singleton.mp h) ▸ hM)
  -- Exact cardinalities of `P_L0D`, `P_AA`, `P_AD`!
  have hcard_L0D : P_L0D.card = Dset.card := by
    refine Finset.card_image_of_injOn fun M₁ hM₁ M₂ hM₂ heq => ?_
    have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hM₁).1).1
    have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hM₂).1).1
    have := congrArg (fun s => s.erase L₀) heq
    simp only [Finset.erase_insert (by simp [h1.symm] : L₀ ∉ ({M₁} : Finset (Finset α))),
      Finset.erase_insert (by simp [h2.symm] : L₀ ∉ ({M₂} : Finset (Finset α)))] at this
    exact Finset.singleton_injective this
  have hcard_AA : P_AA.card = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      (m i * m j - r) := by
    have hinner_card : ∀ (i j : Fin k), i < j →
        (((Ap (v i) ×ˢ Ap (v j)).filter (fun p => Disjoint p.1 p.2)).image
          (fun p => ({p.1, p.2} : Finset (Finset α)))).card = m i * m j - r := by
      intro i j hij
      rw [Finset.card_image_of_injOn]
      · have h := (hAA_pair_card i j hij).2; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hp1A := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
        have hp1B := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
        have hp2A := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
        have hp2B := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
        have hdisj := hAp_disj (v i) (hv_mem i) (v j) (hv_mem j) (fun h => hij.ne (hv_inj h))
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Finset α)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp h1 with e1 | e1
        · rcases Finset.mem_insert.mp h2 with e2 | e2
          · exact (Finset.disjoint_left.mp hdisj hp2A (e2 ▸ hp1B)).elim
          · exact Prod.ext e1 (Finset.mem_singleton.mp e2)
        · exact (Finset.disjoint_left.mp hdisj hp1A ((Finset.mem_singleton.mp e1) ▸ hp2B)).elim
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j hj => hinner_card i j (Finset.mem_filter.mp hj).2
      · intro j₁ hj₁ j₂ hj₂ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        rcases Finset.mem_image.mp h1 with ⟨⟨A₁, B₁⟩, hp1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨A₂, B₂⟩, hp2, heq⟩
        have hB1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
        have hA2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
        have hB2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
        have hB1in : B₁ ∈ ({A₂, B₂} : Finset (Finset α)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hB1in with h | h
        · exact Finset.disjoint_left.mp
            (hAp_disj (v i) (hv_mem i) (v j₁) (hv_mem j₁) (fun he => (Finset.mem_filter.mp hj₁).2.ne (hv_inj he)))
            hA2 (h ▸ hB1)
        · exact Finset.disjoint_left.mp
            (hAp_disj (v j₁) (hv_mem j₁) (v j₂) (hv_mem j₂) (fun he => hne (hv_inj he)))
            hB1 ((Finset.mem_singleton.mp h) ▸ hB2)
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      rcases Finset.mem_biUnion.mp h1 with ⟨j₁, hj₁, h1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨j₂, hj₂, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨⟨A₁, B₁⟩, hp1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨A₂, B₂⟩, hp2, heq⟩
      have hA1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
      have hB1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
      have hA2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
      have hB2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
      have hA1in : A₁ ∈ ({A₂, B₂} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self _ _
      have hA2in : A₂ ∈ ({A₁, B₁} : Finset (Finset α)) := heq.symm ▸ Finset.mem_insert_self _ _
      have hij1 : i₁ < j₁ := (Finset.mem_filter.mp hj₁).2
      have hij2 : i₂ < j₂ := (Finset.mem_filter.mp hj₂).2
      rcases Finset.mem_insert.mp hA1in with h | h
      · exact Finset.disjoint_left.mp (hAp_disj (v i₁) (hv_mem i₁) (v i₂) (hv_mem i₂) (fun he => hne (hv_inj he)))
          hA1 (h ▸ hA2)
      · have h1j2 : i₁ = j₂ := by
          by_contra hne'
          exact Finset.disjoint_left.mp (hAp_disj (v i₁) (hv_mem i₁) (v j₂) (hv_mem j₂) (fun he => hne' (hv_inj he)))
            hA1 ((Finset.mem_singleton.mp h) ▸ hB2)
        rcases Finset.mem_insert.mp hA2in with h' | h'
        · exact Finset.disjoint_left.mp (hAp_disj (v i₁) (hv_mem i₁) (v i₂) (hv_mem i₂) (fun he => hne (hv_inj he)))
            hA1 (h' ▸ hA2)
        · have h2j1 : i₂ = j₁ := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hAp_disj (v i₂) (hv_mem i₂) (v j₁) (hv_mem j₁) (fun he => hne' (hv_inj he)))
              hA2 ((Finset.mem_singleton.mp h') ▸ hB1)
          exact lt_asymm hij1 (by rw [h1j2, ← h2j1]; exact hij2)
  have hcard_AD : P_AD.card = ∑ M ∈ Dset, ∑ i : Fin k, (m i - M.card) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun M hM => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injOn]
        · have h := (hAD_card M hM i).2; omega
        · intro A₁ hA₁ A₂ hA₂ heq
          dsimp only at heq
          have h1 : A₁ ≠ M := fun h => Finset.disjoint_left.mp hAD_disj
            (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).1 (h ▸ hM)
          have h2 : A₂ ≠ M := fun h => Finset.disjoint_left.mp hAD_disj
            (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).1 (h ▸ hM)
          have := congrArg (fun s => s.erase M) heq
          rw [Finset.pair_comm A₁ M, Finset.pair_comm A₂ M,
            Finset.erase_insert (by simp [h1.symm] : M ∉ ({A₁} : Finset (Finset α))),
            Finset.erase_insert (by simp [h2.symm] : M ∉ ({A₂} : Finset (Finset α)))] at this
          exact Finset.singleton_injective this
      · intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        rcases Finset.mem_image.mp h1 with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨A₂, hA₂, heq⟩
        have hA1in : A₁ ∈ ({A₂, M} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hA1in with h | h
        · exact Finset.disjoint_left.mp
            (hAp_disj (v i₁) (hv_mem i₁) (v i₂) (hv_mem i₂) (fun he => hne (hv_inj he)))
            (Finset.mem_filter.mp hA₁).1 (h ▸ (Finset.mem_filter.mp hA₂).1)
        · exact Finset.disjoint_left.mp hAD_disj
            (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).1 ((Finset.mem_singleton.mp h) ▸ hM)
    · intro M₁ hM₁ M₂ hM₂ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      rcases Finset.mem_biUnion.mp h1 with ⟨i₁, _, h1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨i₂, _, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨A₂, hA₂, heq⟩
      have hM1in : M₁ ∈ ({A₂, M₂} : Finset (Finset α)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hM1in with h | h
      · exact Finset.disjoint_left.mp hAD_disj
          (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).1 (h ▸ hM₁)
      · exact hne (Finset.mem_singleton.mp h)
  have hp1_ge : P_L0D.card + P_AA.card + P_AD.card ≤ N.disjointLinePairs := by
    rw [disjointLinePairs_eq_filter]
    have hsub : P_L0D ∪ P_AA ∪ P_AD ⊆ pairs :=
      Finset.union_subset (Finset.union_subset hsub_L0D hsub_AA) hsub_AD
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩),
      Finset.card_union_of_disjoint hdisj_12] at hc
    exact hc
  -- Express `L2.card = 1 + ∑ i, m i + Dset.card`.
  have hb_eq : L2.card = 1 + (∑ i : Fin k, m i) + Dset.card := by
    have hAcard : Aset.card = ∑ i : Fin k, m i := by
      rw [← hAset_biUnion, Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hAp_disj p₁ hp₁ p₂ hp₂ hne),
        ← hv_img, Finset.sum_image (fun i _ j _ h => hv_inj h)]
    have her : (L2.erase L₀).card = Aset.card + Dset.card := by
      rw [← hAD_union, Finset.card_union_of_disjoint hAD_disj]
    have h1 := Finset.card_erase_add_one hL₀
    omega
  -- Prove the pair-counting constraint Eq. (3) over `ℚ` via ordered distinct pairs in `R`!
  have hpair_ineq :
      (∑ i : Fin k, (r : ℚ) / (m i : ℚ)) +
        (D0.card : ℚ) * ((m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1)) / (r : ℚ) ≤
        (r : ℚ) + (k : ℚ) - 1 := by
    let allR := (R ×ˢ R).filter (fun p => p.1 ≠ p.2)
    have hallR_card : allR.card = r * (r - 1) := by
      rw [Finset.card_filter, Finset.sum_product]
      have hinner : ∀ x ∈ R, (∑ y ∈ R, if x ≠ y then 1 else 0) = r - 1 := by
        intro x hx
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have heq : R.filter (fun y => x ≠ y) = R.erase x := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨hy, h⟩ => ⟨h.symm, hy⟩, fun ⟨h, hy⟩ => ⟨hy, h.symm⟩⟩
        rw [heq, Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    let covL (L : Finset α) : Finset (α × α) := ((L ∩ R) ×ˢ (L ∩ R)).filter (fun p => p.1 ≠ p.2)
    have hcov_card : ∀ L : Finset α, (covL L).card = (L ∩ R).card * ((L ∩ R).card - 1) := by
      intro L
      rw [Finset.card_filter, Finset.sum_product]
      have hinner : ∀ x ∈ L ∩ R, (∑ y ∈ L ∩ R, if x ≠ y then 1 else 0) = (L ∩ R).card - 1 := by
        intro x hx
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have heq : (L ∩ R).filter (fun y => x ≠ y) = (L ∩ R).erase x := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨hy, h⟩ => ⟨h.symm, hy⟩, fun ⟨h, hy⟩ => ⟨hy, h.symm⟩⟩
        rw [heq, Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hcov_disj : Set.PairwiseDisjoint (L2.erase L₀ : Set (Finset α)) covL := by
      intro L₁ hL₁ L₂ hL₂ hne
      refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
      simp only [covL, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at h1 h2
      have hL1m := (Finset.mem_erase.mp hL₁).2
      have hL2m := (Finset.mem_erase.mp hL₂).2
      have hle1 := N.card_inter_le_one_of_ne_lines hS
        (N.mem_flats_iff.mp (Finset.mem_filter.mp hL1m).1)
        (N.mem_flats_iff.mp (Finset.mem_filter.mp hL2m).1)
        (Finset.mem_filter.mp hL1m).2 (Finset.mem_filter.mp hL2m).2 hne
      have hsub2 : ({x, y} : Finset α) ⊆ L₁ ∩ L₂ := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_inter.mpr ⟨h1.1.1.1, h2.1.1.1⟩
        · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨h1.1.2.1, h2.1.2.1⟩
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair h1.2] at hc; omega
    have hcov_sub : (Aset ∪ D0).biUnion covL ⊆ allR := by
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hxy⟩
      simp only [covL, allR, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hxy ⊢
      exact ⟨⟨hxy.1.1.2, hxy.1.2.2⟩, hxy.2⟩
    have hAD0_sub : Aset ∪ D0 ⊆ L2.erase L₀ :=
      Finset.union_subset (Finset.filter_subset _ _)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hAD0_disj : Disjoint Aset D0 := Disjoint.mono_right (Finset.filter_subset _ _) hAD_disj
    have htot_nat : (∑ i : Fin k, ∑ L ∈ Ap (v i), (covL L).card) +
        (∑ M ∈ D0, (covL M).card) ≤ r * (r - 1) := by
      have hc := Finset.card_le_card hcov_sub
      rw [hallR_card, Finset.card_biUnion (hcov_disj.subset hAD0_sub),
        Finset.sum_union hAD0_disj] at hc
      have hA_eq : ∑ L ∈ Aset, (covL L).card = ∑ i : Fin k, ∑ L ∈ Ap (v i), (covL L).card := by
        rw [← hAset_biUnion, Finset.sum_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hAp_disj p₁ hp₁ p₂ hp₂ hne),
          ← hv_img, Finset.sum_image (fun i _ j _ h => hv_inj h)]
      rwa [hA_eq] at hc
    -- Cauchy–Schwarz for each `i : Fin k`: `r * (r / m i - 1) ≤ ∑_{L ∈ Ap (v i)} |L ∩ R| * (|L ∩ R| - 1)`!
    have hCS_i : ∀ i : Fin k,
        (r : ℚ) * ((r : ℚ) / (m i : ℚ) - 1) ≤ ∑ L ∈ Ap (v i), ((covL L).card : ℚ) := by
      intro i
      have hLR : ∀ L ∈ Ap (v i), L ∩ R = L.erase (v i) := fun L hL => by
        have hsubR := ((hAp_part_R (v i) (hv_mem i)).1 L hL).2.1
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxL, hxR⟩; exact ⟨fun h => (Finset.mem_compl.mp hxR) (h ▸ hv_mem i), hxL⟩
        · intro hx; exact ⟨hx.2, hsubR (Finset.mem_erase.mpr hx)⟩
      have hsum_s : ∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ) = (r : ℚ) := by
        have h1 : ∑ L ∈ Ap (v i), (L ∩ R).card = r := by
          rw [← hR_sum i]; exact Finset.sum_congr rfl fun L hL => by rw [hLR L hL]
        exact_mod_cast h1
      have hcs : (∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ)) ^ 2 ≤
          ((Ap (v i)).card : ℚ) * ∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ) ^ 2 := by
        have hnn : (0 : ℚ) ≤ ∑ L₁ ∈ Ap (v i), ∑ L₂ ∈ Ap (v i),
            (((L₁ ∩ R).card : ℚ) - ((L₂ ∩ R).card : ℚ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ L₁ ∈ Ap (v i), ∑ L₂ ∈ Ap (v i),
              (((L₁ ∩ R).card : ℚ) - ((L₂ ∩ R).card : ℚ)) ^ 2 =
            2 * ((Ap (v i)).card : ℚ) * (∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ) ^ 2) -
              2 * (∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ)) ^ 2 := by
          have h1 : ∀ L₁ L₂ : Finset α,
              (((L₁ ∩ R).card : ℚ) - ((L₂ ∩ R).card : ℚ)) ^ 2 =
                ((L₁ ∩ R).card : ℚ) ^ 2 - 2 * (((L₁ ∩ R).card : ℚ) * ((L₂ ∩ R).card : ℚ)) +
                  ((L₂ ∩ R).card : ℚ) ^ 2 := fun _ _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul, sq]
          ring
        linarith
      rw [hsum_s] at hcs
      have hmi_pos : (0 : ℚ) < (m i : ℚ) := by exact_mod_cast hm_pos i
      have hsq_ge : (r : ℚ) ^ 2 / (m i : ℚ) ≤ ∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ) ^ 2 := by
        rw [div_le_iff₀ hmi_pos]; linarith
      have hcov_q : ∑ L ∈ Ap (v i), ((covL L).card : ℚ) =
          (∑ L ∈ Ap (v i), ((L ∩ R).card : ℚ) ^ 2) - (r : ℚ) := by
        rw [← hsum_s, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [hcov_card L]
        have hpos1 : 1 ≤ (L ∩ R).card := by
          rw [hLR L hL]; exact Finset.card_pos.mpr ((hAp_part_R (v i) (hv_mem i)).1 L hL).1
        rw [Nat.cast_mul, Nat.cast_sub hpos1, Nat.cast_one]; ring
      rw [hcov_q]
      have hid : (r : ℚ) * ((r : ℚ) / (m i : ℚ) - 1) = (r : ℚ) ^ 2 / (m i : ℚ) - (r : ℚ) := by ring
      linarith
    have hD0_sum : ∑ M ∈ D0, ((covL M).card : ℚ) =
        (D0.card : ℚ) * ((m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1)) := by
      have hterm : ∀ M ∈ D0, ((covL M).card : ℚ) =
          (m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1) := by
        intro M hM
        have hMD := (Finset.mem_filter.mp hM).1
        have hMeq := (Finset.mem_filter.mp hM).2 ⟨0, by omega⟩
        have hMsubR : M ⊆ R := Finset.subset_compl_iff_disjoint_left.mpr (Finset.mem_filter.mp hMD).2.symm
        rw [hcov_card M, Finset.inter_eq_left.mpr hMsubR, hMeq]
        have hge1 : 1 ≤ m ⟨0, by omega⟩ := hm_pos ⟨0, by omega⟩
        rw [Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have htot_q :
        (∑ i : Fin k, (r : ℚ) * ((r : ℚ) / (m i : ℚ) - 1)) +
          (D0.card : ℚ) * ((m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1)) ≤
          (r : ℚ) * ((r : ℚ) - 1) := by
      have h1 : ∑ i : Fin k, (r : ℚ) * ((r : ℚ) / (m i : ℚ) - 1) ≤
          ∑ i : Fin k, ∑ L ∈ Ap (v i), ((covL L).card : ℚ) := Finset.sum_le_sum fun i _ => hCS_i i
      have hcast : (∑ i : Fin k, ∑ L ∈ Ap (v i), ((covL L).card : ℚ)) +
          ∑ M ∈ D0, ((covL M).card : ℚ) ≤ (r : ℚ) * ((r : ℚ) - 1) := by
        have hnat : ((∑ i : Fin k, ∑ L ∈ Ap (v i), (covL L).card) + ∑ M ∈ D0, (covL M).card : ℚ) ≤
            ((r * (r - 1) : ℕ) : ℚ) := by exact_mod_cast htot_nat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hnat
        simpa [Nat.cast_add, Nat.cast_sum] using hnat
      rw [hD0_sum] at hcast
      linarith
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hrew_sum : ∑ i : Fin k, (r : ℚ) * ((r : ℚ) / (m i : ℚ) - 1) =
        (r : ℚ) * (∑ i : Fin k, (r : ℚ) / (m i : ℚ)) - (k : ℚ) * (r : ℚ) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrew_sum] at htot_q
    have hdiv := div_le_div_of_nonneg_right htot_q hr_pos.le
    have hL : ((r : ℚ) * (∑ i : Fin k, (r : ℚ) / (m i : ℚ)) - (k : ℚ) * (r : ℚ) +
        (D0.card : ℚ) * ((m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1))) / (r : ℚ) =
        (∑ i : Fin k, (r : ℚ) / (m i : ℚ)) - (k : ℚ) +
        (D0.card : ℚ) * ((m ⟨0, by omega⟩ : ℚ) * ((m ⟨0, by omega⟩ : ℚ) - 1)) / (r : ℚ) := by
      field_simp [hr_pos.ne']
    have hR : (r : ℚ) * ((r : ℚ) - 1) / (r : ℚ) = (r : ℚ) - 1 := by field_simp [hr_pos.ne']
    linarith
  -- Apply `phi_sub_d0_nonneg` and finish!
  have halg := phi_sub_d0_nonneg hk3 hr2 m hm_mono hm_pos hm_le_r hr_le_mk hr_le_m01 hd0_cond hpair_ineq
  have hAD_lb : (Dset.card : ℚ) - (D0.card : ℚ) ≤ (P_AD.card : ℚ) := by
    rw [hcard_AD]
    have hsplit := Finset.sum_filter_add_sum_filter_not Dset (fun M => ∀ i : Fin k, M.card = m i)
      (fun M => ∑ i : Fin k, (m i - M.card))
    have hge1 : ∀ M ∈ Dset.filter (fun M => ¬ ∀ i : Fin k, M.card = m i),
        1 ≤ ∑ i : Fin k, (m i - M.card) := by
      intro M hM
      have hMD := (Finset.mem_filter.mp hM).1
      have hnot := (Finset.mem_filter.mp hM).2
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hle := (hAD_card M hMD i₀).1
      have hpos : 1 ≤ m i₀ - M.card := by omega
      exact le_trans hpos (Finset.single_le_sum (f := fun i : Fin k => m i - M.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
    have hsum_ge : (Dset.filter (fun M => ¬ ∀ i : Fin k, M.card = m i)).card ≤
        ∑ M ∈ Dset, ∑ i : Fin k, (m i - M.card) := by
      calc (Dset.filter (fun M => ¬ ∀ i : Fin k, M.card = m i)).card
            = ∑ _M ∈ Dset.filter (fun M => ¬ ∀ i : Fin k, M.card = m i), 1 := by simp
        _ ≤ ∑ M ∈ Dset.filter (fun M => ¬ ∀ i : Fin k, M.card = m i), ∑ i : Fin k, (m i - M.card) :=
              Finset.sum_le_sum hge1
        _ ≤ ∑ M ∈ Dset, ∑ i : Fin k, (m i - M.card) := by omega
    have hcompl : D0.card + (Dset.filter (fun M => ¬ ∀ i : Fin k, M.card = m i)).card = Dset.card := by
      have h := Finset.sum_filter_add_sum_filter_not Dset (fun M => ∀ i : Fin k, M.card = m i) (fun _ => 1)
      simpa [D0] using h
    have hnat : Dset.card ≤ D0.card + ∑ M ∈ Dset, ∑ i : Fin k, (m i - M.card) := by omega
    have hq : (Dset.card : ℚ) ≤ (D0.card : ℚ) + ((∑ M ∈ Dset, ∑ i : Fin k, (m i - M.card) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hAA_eq_q : (P_AA.card : ℚ) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        ((m i : ℚ) * (m j : ℚ) - (r : ℚ)) := by
    rw [hcard_AA]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hle := (hAA_pair_card i j (Finset.mem_filter.mp hj).2).1
    rw [Nat.cast_sub hle, Nat.cast_mul]
  have hfinal_q : 2 * (L2.card : ℚ) - 2 * ((Fintype.card α : ℕ) : ℚ) ≤ (N.disjointLinePairs : ℚ) := by
    have hp1_q : (P_L0D.card : ℚ) + (P_AA.card : ℚ) + (P_AD.card : ℚ) ≤ (N.disjointLinePairs : ℚ) := by
      exact_mod_cast hp1_ge
    have hb_q : (L2.card : ℚ) = 1 + (∑ i : Fin k, (m i : ℚ)) + (Dset.card : ℚ) := by
      have : (L2.card : ℚ) = ((1 + (∑ i : Fin k, m i) + Dset.card : ℕ) : ℚ) := by exact_mod_cast hb_eq
      simpa [Nat.cast_add, Nat.cast_sum] using this
    have hn_q : ((Fintype.card α : ℕ) : ℚ) = (k : ℚ) + (r : ℚ) := by exact_mod_cast hkr.symm
    rw [hcard_L0D, hAA_eq_q] at hp1_q
    rw [hb_q, hn_q]
    linarith
  have hfinal_z : 2 * (L2.card : ℤ) - 2 * (Fintype.card α : ℤ) ≤ (N.disjointLinePairs : ℤ) := by
    have hcast : ((2 * (L2.card : ℤ) - 2 * (Fintype.card α : ℤ) : ℤ) : ℚ) ≤
        ((N.disjointLinePairs : ℤ) : ℚ) := by
      push_cast
      exact hfinal_q
    exact Int.cast_le.mp hcast
  exact hfinal_z

/-- Unconditional form of Lemma 4.1 for all simple rank-3 matroids (including `U_{3, 4}`):
`2 * (W₂ - W₁) ≤ p₁ + (if N ≅ U_{3,4} then 1 else 0)`. -/
lemma rank3_p1_with_u34_slack (N : FinMatroid α) (hS : N.IsSimple) (hr : N.rank = 3) :
    2 * ((N.flats.filter (fun L => N.rk L = 2)).card : ℤ) -
      2 * ((N.flats.filter (fun P => N.rk P = 1)).card : ℤ) ≤
      (N.disjointLinePairs : ℤ) +
        if Fintype.card α = 4 ∧ ∀ A : Finset α, N.rk A = min 3 A.card then 1 else 0 := by
  split_ifs with hU
  · obtain ⟨h1, h2, h3⟩ := N.rank3_u34_exact hU.1 hU.2
    rw [h1, h2, h3]; norm_num
  · rw [add_zero]
    exact N.rank3_p1_ge_two_excess_proof hS hr hU

/-! ### 3. Contraction Transfer of `disjointLinePairs` from `M` to `si(M / p)` -/

/-- In a simple rank-4 matroid `M` and point `p : α`, the number of disjoint line pairs in the
simple rank-3 contraction `si(M / p) = M.contractFlat {p}` equals the number of unordered pairs
`{H₁, H₂}` of hyperplanes of `M` whose intersection is `{p}`. -/
lemma contractFlat_singleton_disjointLinePairs (M : FinMatroid α) (hS : M.IsSimple) (_hr : M.rank = 4)
    (p : α) :
    (M.contractFlat (M.isFlat_singleton_of_isSimple hS p)).disjointLinePairs =
      (((M.slice M.botFlat Finset.univ 3).powersetCard 2).filter
        (fun e => meetOfPair e = {p})).card := by
  have hFp := M.isFlat_singleton_of_isSimple hS p
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hp_rk : M.rk {p} = 1 := M.rk_singleton_of_isSimple hS p
  let N := M.contractFlat hFp
  rw [N.disjointLinePairs_eq_filter]
  let LN := N.flats.filter (fun S => N.rk S = 2)
  let H3 := M.slice M.botFlat Finset.univ 3
  have hlift_H3 : ∀ S ∈ LN, M.liftCover {p} S ∈ H3 := by
    intro S hSmem
    simp only [LN, Finset.mem_filter, mem_flats_iff, N, contractFlat_rk, hp_rk] at hSmem
    have hge : 1 ≤ M.rk (M.liftCover {p} S) := hp_rk ▸ M.rk_mono (M.subset_liftCover {p} S)
    exact (M.mem_slice_iff).mpr ⟨M.isFlat_liftCover_of_isFlat hFp hSmem.1,
      by rw [hbot]; exact Finset.empty_subset _, Finset.subset_univ _, by rw [M.rk_botFlat]; omega⟩
  refine Finset.card_bij (fun e _ => e.image (M.liftCover {p})) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at he
    obtain ⟨S₁, S₂, hne, rfl⟩ := Finset.card_eq_two.mp he.1.2
    have hS1 := he.1.1 (Finset.mem_insert_self _ _)
    have hS2 := he.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hd := he.2 S₁ (Finset.mem_insert_self _ _) S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
    have hS1f := N.mem_flats_iff.mp (Finset.mem_filter.mp hS1).1
    have hS2f := N.mem_flats_iff.mp (Finset.mem_filter.mp hS2).1
    have hne_lift : M.liftCover {p} S₁ ≠ M.liftCover {p} S₂ := fun heq => hne (by
      rw [← M.flatToCover_liftCover_of_isFlat hFp hS1f, ← M.flatToCover_liftCover_of_isFlat hFp hS2f, heq])
    rw [Finset.image_insert, Finset.image_singleton]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne_lift⟩, ?_⟩
    · intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH
      · exact hlift_H3 S₁ hS1
      · rw [Finset.mem_singleton.mp hH]; exact hlift_H3 S₂ hS2
    · rw [meetOfPair_pair, ← M.liftCover_inter hFp, Finset.disjoint_iff_inter_eq_empty.mp hd,
        M.liftCover_empty]
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at he₁ he₂
    have hsub1 := he₁.1.1
    have hsub2 := he₂.1.1
    ext S
    constructor
    · intro hS1
      have himg : M.liftCover {p} S ∈ e₂.image (M.liftCover {p}) :=
        heq ▸ Finset.mem_image.mpr ⟨S, hS1, rfl⟩
      rcases Finset.mem_image.mp himg with ⟨T, hT2, hTeq⟩
      have hSf := N.mem_flats_iff.mp (Finset.mem_filter.mp (hsub1 hS1)).1
      have hTf := N.mem_flats_iff.mp (Finset.mem_filter.mp (hsub2 hT2)).1
      have hST : T = S := by
        rw [← M.flatToCover_liftCover_of_isFlat hFp hTf, ← M.flatToCover_liftCover_of_isFlat hFp hSf, hTeq]
      exact hST ▸ hT2
    · intro hS2
      have himg : M.liftCover {p} S ∈ e₁.image (M.liftCover {p}) :=
        heq.symm ▸ Finset.mem_image.mpr ⟨S, hS2, rfl⟩
      rcases Finset.mem_image.mp himg with ⟨T, hT1, hTeq⟩
      have hSf := N.mem_flats_iff.mp (Finset.mem_filter.mp (hsub2 hS2)).1
      have hTf := N.mem_flats_iff.mp (Finset.mem_filter.mp (hsub1 hT1)).1
      have hST : T = S := by
        rw [← M.flatToCover_liftCover_of_isFlat hFp hTf, ← M.flatToCover_liftCover_of_isFlat hFp hSf, hTeq]
      exact hST ▸ hT1
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at he
    obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp he.1.2
    have hH1 := (M.mem_slice_iff).mp (he.1.1 (Finset.mem_insert_self _ _))
    have hH2 := (M.mem_slice_iff).mp (he.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hinter : H₁ ∩ H₂ = {p} := by have he2 := he.2; rwa [meetOfPair_pair] at he2
    have hp1 : ({p} : Finset α) ⊆ H₁ := hinter ▸ Finset.inter_subset_left
    have hp2 : ({p} : Finset α) ⊆ H₂ := hinter ▸ Finset.inter_subset_right
    let S₁ := M.flatToCover {p} H₁
    let S₂ := M.flatToCover {p} H₂
    have hlift1 : M.liftCover {p} S₁ = H₁ := M.liftCover_flatToCover hFp hH1.1 hp1
    have hlift2 : M.liftCover {p} S₂ = H₂ := M.liftCover_flatToCover hFp hH2.1 hp2
    have hS1_LN : S₁ ∈ LN := Finset.mem_filter.mpr
      ⟨N.mem_flats_iff.mpr (M.isFlat_flatToCover_of_isFlat hFp hH1.1 hp1),
       by simp [N, contractFlat_rk, hlift1, hH1.2.2.2, M.rk_botFlat, hp_rk]⟩
    have hS2_LN : S₂ ∈ LN := Finset.mem_filter.mpr
      ⟨N.mem_flats_iff.mpr (M.isFlat_flatToCover_of_isFlat hFp hH2.1 hp2),
       by simp [N, contractFlat_rk, hlift2, hH2.2.2.2, M.rk_botFlat, hp_rk]⟩
    have hneS : S₁ ≠ S₂ := fun h => hne (by rw [← hlift1, ← hlift2, h])
    have hdisjS : Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.mpr fun P hP1 hP2 => ?_
      have h1 : P.1 ⊆ H₁ := (Finset.mem_filter.mp hP1).2
      have h2 : P.1 ⊆ H₂ := (Finset.mem_filter.mp hP2).2
      have hsub : P.1 ⊆ {p} := fun x hx => by
        rw [← hinter]; exact Finset.mem_inter.mpr ⟨h1 hx, h2 hx⟩
      have hPrk := ((M.mem_slice_iff).mp P.2).2.2.2
      have hle := M.rk_mono hsub
      omega
    refine ⟨{S₁, S₂}, ?_, by rw [Finset.image_insert, Finset.image_singleton, hlift1, hlift2]⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair hneS⟩, ?_⟩
    · intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hS1_LN
      · rwa [Finset.mem_singleton.mp hS]
    · intro A hA B hB hAB
      rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
      · exact (hAB rfl).elim
      · rw [Finset.mem_singleton.mp hB]; exact hdisjS
      · rw [Finset.mem_singleton.mp hA]; exact hdisjS.symm
      · rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB] at hAB; exact (hAB rfl).elim

end ZmRank5RealRoots.FinMatroid
