/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CountingRealizations

/-!
# Pivot plans and reconstruction

A pivot plan `Plan m` has `r` pivot rows `row`, a denominator `den` and an integer
coefficient matrix `coeff`. It is certified for `G` at `n` columns (`Plan.Certified`) when
`den > 0`, `r ≤ n`, the pivot rows are distinct and `den • G = coeff * G[I, ·]` for the pivot
rows `I`. `Plan.forces` shows that a certified plan satisfies
`coeff * A.submatrix row id = den • A` for every realization `A` of `G`, and
`Plan.candidate_rows` recovers `A` from its pivot rows by exact division.
-/

public section


namespace HadamardCount.Listing
/-- Pivot reconstruction plan for an `m`-row matrix: pivot count, pivot row indices, common
denominator, and integer coefficient matrix. -/
structure Plan (m : ℕ) where
  /-- Number of selected pivot rows. -/
  r : ℕ
  /-- Map giving the `r` pivot row indices in `Fin m`. -/
  row : Fin r → Fin m
  /-- Common integer denominator for row reconstruction. -/
  den : ℤ
  /-- `m × r` integer matrix of reconstruction numerators. -/
  coeff : ZMat m r

/-- Predicate that `P` has `den > 0`, `r ≤ n`, injective pivot rows, and satisfies
`P.den * G i j = ∑ a, P.coeff i a * G (P.row a) j` for all `i, j`. -/
@[expose] def Plan.Certified {m : ℕ} (P : Plan m) (n : ℕ) (G : ZMat m m) : Prop :=
  0<P.den ∧ P.r≤n ∧ Function.Injective P.row ∧
    ∀ i j, P.den * G i j = ∑ a, P.coeff i a * G (P.row a) j

/-- Residual matrix `P.den • 1 - P.coeff * 1[P.row, ·]` annihilating `G` for a certified plan. -/
@[expose] def Plan.residual {m : ℕ} (P : Plan m) : ZMat m m :=
  P.den • 1 - P.coeff * (1 : ZMat m m).submatrix P.row (Equiv.refl _)

theorem Plan.residual_mul {m n : ℕ} (P : Plan m) (A : ZMat m n) :
    P.residual * A = P.den • A - P.coeff * (A.submatrix P.row id) := by
  rw [Plan.residual, Matrix.sub_mul, Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.one_submatrix_mul]
  rfl

theorem Plan.forces {m n : ℕ} {G : ZMat m m} {P : Plan m} (hc : P.Certified n G)
    {A : ZMat m n} (hg : rowGram A = G) :
    P.coeff * (A.submatrix P.row id) = P.den • A := by
  have hr : P.residual * G = 0 := by
    rw [P.residual_mul, sub_eq_zero]; ext i j; exact hc.2.2.2 i j
  have hzero : rowGram (P.residual*A) = 0 := by
    calc
      rowGram (P.residual*A) = (P.residual*rowGram A)*P.residual.transpose := by
        simp only [rowGram,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = 0 := by rw [hg,hr,Matrix.zero_mul]
  have hh : P.residual * A = 0 := by
    ext i j
    have h := Counting.entry_sq_le_diag (P.residual*A) i j
    rw [hzero,Matrix.zero_apply] at h
    change _ = 0; nlinarith
  rw [P.residual_mul,sub_eq_zero] at hh
  exact hh.symm

/-- Reconstructed numerator matrix `P.coeff * Q` before division by `P.den`. -/
@[expose] def Plan.numerator {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) : ZMat m n := P.coeff * Q
/-- Candidate `m × n` integer matrix obtained by entrywise division of `P.numerator Q` by
`P.den`. -/
@[expose] def Plan.candidate {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) : ZMat m n :=
  fun i j => P.numerator Q i j / P.den

theorem Plan.candidate_rows {m n : ℕ} {G : ZMat m m} {P : Plan m} (hc : P.Certified n G)
    {A : ZMat m n} (hg : rowGram A = G) : P.candidate (A.submatrix P.row id) = A := by
  ext i j
  simp only [Plan.candidate, Plan.numerator,P.forces hc hg,Matrix.smul_apply,smul_eq_mul,
    Int.mul_ediv_cancel_left _ (ne_of_gt hc.1)]

end HadamardCount.Listing
