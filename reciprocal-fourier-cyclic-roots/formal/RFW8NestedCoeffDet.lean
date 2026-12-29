module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Exact low coefficient Laplace recursion. Its only finite matrix
indices are those of the supplied actual square matrix. -/
@[expose] def coeffDet : (n : ℕ) → Matrix (Fin n) (Fin n) (ℕ → R) → ℕ → R
  | 0,_,r => if r=0 then 1 else 0
  | n+1,A,r =>
    ∑ j : Fin (n+1), (-1 : R)^j.val *
      ∑ k ∈ Finset.range (r+1), A 0 j k *
        coeffDet n (A.submatrix Fin.succ j.succAbove) (r-k)

/-- Ordinary polynomial determinant coefficient, exactly rather than
by comparing any evaluated matrices. -/
theorem coeff_det_read (n : ℕ) (A : Matrix (Fin n) (Fin n) R[X]) (r : ℕ) :
    A.det.coeff r = coeffDet n (A.map (fun p r => p.coeff r)) r := by
  induction n generalizing r with
  | zero => simp [Matrix.det_fin_zero,coeffDet,coeff_one]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero,finsetSum_coeff,coeffDet]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,show (-1 : R[X])^j.val = C ((-1 : R)^j.val) by
      simp only [map_pow,map_neg,map_one],coeff_C_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply congrArg (fun x : R => (-1 : R)^j.val*x)
    apply Finset.sum_congr rfl
    intro k _
    rw [ih]; rfl

end RF.Central11.W8Nested
