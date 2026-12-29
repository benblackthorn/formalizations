module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Monoid

public section

/-! An exact first-order determinant quotient. The remainder is continuous
jointly in the scalar and in the matrix, not only along a fixed line. -/

noncomputable section
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of all principal minors of the specified size in the determinant expansion. -/
private def minorSum (B : Matrix ι ι ℂ) (m : ℕ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard m,
    (B.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

/-- Determinant expansion from the quadratic term onward after removing the factor `z²`. -/
def detTail (B : Matrix ι ι ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (Fintype.card ι + 1), minorSum B (k + 1 + 1) * z ^ k

theorem detTail_eq_principal_sum (B : Matrix ι ι ℂ) (z : ℂ) :
    detTail B z = ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard (k + 1 + 1),
        (B.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) * z ^ k := by
  unfold detTail minorSum
  rfl

/-- Difference quotient for the determinant at the identity, extended by the trace at zero. -/
@[expose] def detSlope (B : Matrix ι ι ℂ) (z : ℂ) : ℂ := B.trace + detTail B z * z

theorem det_expansion (B : Matrix ι ι ℂ) (z : ℂ) :
    (1 + z • B).det = 1 + detSlope B z * z := by
  let p := (1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).det.divX.divX
  have coeff (k : ℕ) : p.coeff k = minorSum B (k + 1 + 1) := by
    unfold p minorSum
    rw [Polynomial.coeff_divX, Polynomial.coeff_divX,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have degree : p.natDegree ≤ Fintype.card ι := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have empty : (Finset.univ : Finset ι).powersetCard (k + 1 + 1) = ∅ := by
      apply Finset.powersetCard_eq_empty.mpr
      rw [Finset.card_univ]
      exact lt_trans (lt_trans hk (Nat.lt_succ_self k)) (Nat.lt_succ_self (k + 1))
    rw [coeff, minorSum, empty, Finset.sum_empty]
  have eval : p.eval z = detTail B z := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le degree)]
    simp only [coeff, detTail]
  rw [Matrix.det_one_add_smul]
  change 1 + B.trace * z + p.eval z * z ^ 2 = _
  rw [eval, detSlope]
  ring

theorem continuous_detSlope :
    Continuous (fun p : Matrix ι ι ℂ × ℂ => detSlope p.1 p.2) := by
  have first : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.1) := continuous_fst
  have last : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.2) := continuous_snd
  have cm (m : ℕ) : Continuous (fun p : Matrix ι ι ℂ × ℂ => minorSum p.1 m) := by
    unfold minorSum
    refine continuous_finsetSum (f := fun s : Finset ι => fun p : Matrix ι ι ℂ × ℂ =>
      (p.1.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det)
      ((Finset.univ : Finset ι).powersetCard m) ?_
    intro s _
    exact (first.matrix_submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).matrix_det
  have tail : Continuous (fun p : Matrix ι ι ℂ × ℂ => detTail p.1 p.2) := by
    unfold detTail
    refine continuous_finsetSum (f := fun k : ℕ => fun p : Matrix ι ι ℂ × ℂ =>
      minorSum p.1 (k + 1 + 1) * p.2 ^ k) (Finset.range (Fintype.card ι + 1)) ?_
    intro k _
    exact (cm (k + 1 + 1)).mul (last.pow k)
  exact first.matrix_trace.add (tail.mul last)

end Butson.SheetMeasure
end
