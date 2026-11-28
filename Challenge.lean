module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Real-Rootedness of Matroid `Z`-Polynomials in Rank `≤ 5` (Exact Sharp Threshold `r ≤ 5` vs. `r ≥ 6`)

This challenge uses the exact same `FinMatroid`, lattice-of-flats, Möbius function, characteristic
polynomial, Kazhdan–Lusztig polynomial `P_M(t)` (Elias–Proudfoot–Wakefield 2016), and
`Z`-polynomial `Z_M(t)` (Proudfoot–Xu–Young 2018) definitions as `ZmRank5`, `ZmRank6`, and
`ZmRank4RealRoots`.

Combined with `ZmRank6` (infinitely many simple connected rank-6 matroids whose `Z`-polynomial is
not log-concave and hence not real-rooted), this establishes `r = 6` as the exact sharp minimum
rank for both non-real-rootedness and non-log-concavity of matroid `Z`-polynomials.

It states:
1. Calibrations on `U_{5, 5}` (`γ₂ = 0`, `Δ₅ = 0`, sharp equality) and `U_{5, 7}` (simple,
   connected, non-two-plane union, `Z_{U_{5, 7}}(t) = 1 + 35t + 140t² + 140t³ + 35t⁴ + t⁵`,
   `Δ₅ = 740`).
2. Rank-5 line-plane incidence bound `|𝒰₄(M)| ≤ |𝒫₃(M)|` for every simple rank-5 matroid `M`.
3. Elementary rank-5 `γ`-positivity `γ₂(M) = z₂(M) - 3 z₁(M) + 5 ≥ 0`.
4. Sharp rank-5 discriminant bound `Δ₅(M) = z₁(M)² + 2 z₁(M) + 5 - 4 z₂(M) ≥ 0`, with strict
   positivity `Δ₅(M) ≥ 1` for every connected rank-5 matroid that is not a two-plane union.
5. Complete real-rootedness (with all roots strictly negative) of `Z_M(t)` for every finite
   matroid `M` of rank `≤ 5`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank5RealRoots

/-- A finite matroid on a finite ground set `α`, specified by the three standard Whitney–Oxley
rank axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The rank function on subsets of the ground set. -/
  rk : Finset α → ℕ
  /-- Subcardinality: the rank of any subset is at most its cardinality. -/
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  /-- Monotonicity: larger subsets have at least as large rank. -/
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  /-- Submodularity: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of the matroid `M`. -/
def rank (M : FinMatroid α) : ℕ := M.rk Finset.univ

/-- A finite matroid is simple iff it has no loops and no parallel elements (equivalently,
every subset of cardinality at most 2 has rank equal to its cardinality). -/
def IsSimple (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, A.card ≤ 2 → M.rk A = A.card

/-- Standard Tutte 2-connectivity (matroid connectedness): `M` has no 1-separation. -/
def IsConnected (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, 1 ≤ A.card → 1 ≤ Aᶜ.card → M.rank + 1 ≤ M.rk A + M.rk Aᶜ

/-- A subset `F` is a flat (closed set) of `M` iff adding any element outside `F` strictly
increases its rank. -/
def IsFlat (M : FinMatroid α) (F : Finset α) : Prop :=
  ∀ x : α, x ∉ F → M.rk F < M.rk (insert x F)

/-- The finite set of all flats of `M`. -/
noncomputable def flats (M : FinMatroid α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter M.IsFlat

/-- The bottom flat of `M` (the set of loops; empty when `M` is simple). -/
noncomputable def botFlat (M : FinMatroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk {x} = 0)

/-- The closed interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def interval (M : FinMatroid α) (F G : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => F ⊆ H ∧ H ⊆ G)

/-- The Möbius function `μ(F, G)` on the lattice of flats of `M`, defined by the standard
poset recursion `∑_{F ≤ H ≤ G} μ(F, H) = δ_{F, G}`. -/
noncomputable def mu (M : FinMatroid α) (F G : Finset α) : ℤ :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ (M.interval F G).erase G,
      if M.rk H - M.rk F < M.rk G - M.rk F then mu M F H else 0
  else 0
termination_by M.rk G - M.rk F

/-- The characteristic polynomial `χ_{[F, G]}(t) = ∑_{H ∈ [F, G]} μ(F, H) t^{rk(G) - rk(H)}`
of the interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def charPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)

/-- Truncate a polynomial to its terms of degree strictly less than `n`. -/
noncomputable def lowTrunc (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * Polynomial.X ^ k

/-- The Kazhdan–Lusztig polynomial `P_{[F, G]}(t)` (Elias–Proudfoot–Wakefield 2016). -/
noncomputable def klPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else
      let rhs : ℤ[X] :=
        ∑ H ∈ (M.interval F G).erase F,
          if M.rk G - M.rk H < M.rk G - M.rk F then
            M.charPoly F H * klPoly M H G
          else 0;
      - lowTrunc ((M.rk G - M.rk F + 1) / 2) rhs
  else 0
termination_by M.rk G - M.rk F

/-- The `Z`-polynomial `Z_M(t) = ∑_{F ∈ L(M)} t^{rk(F)} P_{M/F}(t)` (Proudfoot–Xu–Young 2018). -/
noncomputable def zPoly (M : FinMatroid α) : ℤ[X] :=
  ∑ F ∈ M.interval M.botFlat Finset.univ,
    Polynomial.X ^ (M.rk F - M.rk M.botFlat) * M.klPoly F Finset.univ

/-- A matroid `M` is a two-plane union iff its ground set is covered by two rank-3 flats
`S₁, S₂` (equivalently, its simplification `si(M)` is a union of two rank-3 flats). -/
def IsTwoPlaneUnion (M : FinMatroid α) : Prop :=
  ∃ S₁ S₂ : Finset α,
    M.IsFlat S₁ ∧ M.IsFlat S₂ ∧ M.rk S₁ = 3 ∧ M.rk S₂ = 3 ∧ S₁ ∪ S₂ = Finset.univ

end FinMatroid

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
  sorry

/-- **Calibration 2 (`U_{5, 7}`):** Simple, connected, non-two-plane rank-5 calibration witness
with `Z_{U_{5, 7}}(t) = 1 + 35t + 140t² + 140t³ + 35t⁴ + t⁵` and `Δ₅ = 740`. -/
theorem zPoly_u57_calibration :
    ∃ M : FinMatroid (Fin 7),
      (∀ A : Finset (Fin 7), M.rk A = min 5 A.card) ∧
      M.IsSimple ∧ M.IsConnected ∧ ¬ M.IsTwoPlaneUnion ∧ M.rank = 5 ∧
      M.zPoly = 1 + 35 * Polynomial.X + 140 * Polynomial.X ^ 2 +
        140 * Polynomial.X ^ 3 + 35 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
      M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 = 740 := by
  sorry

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
  sorry

/-- **Proposition 3.1 (Elementary Rank-5 `γ`-Positivity):** For every finite matroid `M` of
rank `5`, `γ₂(M) = z₂(M) - 3 z₁(M) + 5 ≥ 0`. -/
theorem zPoly_rank5_gamma2_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 5 →
      0 ≤ M.zPoly.coeff 2 - 3 * M.zPoly.coeff 1 + 5 := by
  sorry

/-- **Main Discriminant Theorem (Rank `5`):** For every finite matroid `M` of rank `5`,
`Δ₅(M) = z₁(M)² + 2 z₁(M) + 5 - 4 z₂(M) ≥ 0`, with strict positivity `Δ₅(M) ≥ 1` whenever `M`
is connected and not a two-plane union. -/
theorem zPoly_rank5_disc_nonneg :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank = 5 →
      0 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2 ∧
      (M.IsConnected → ¬ M.IsTwoPlaneUnion →
        1 ≤ M.zPoly.coeff 1 ^ 2 + 2 * M.zPoly.coeff 1 + 5 - 4 * M.zPoly.coeff 2) := by
  sorry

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
  sorry

end ZmRank5RealRoots
