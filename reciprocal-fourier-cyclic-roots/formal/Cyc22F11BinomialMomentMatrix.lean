module

public import Cyc22PrimeInterpolation
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Field.ZMod

public section

/-! The literal binomial moment matrix in the residue field F11. Rows are moment degrees and
columns are distinct exponent residues. The falling factorial is monic of its own degree, so its
evaluation matrix has Vandermonde determinant. At a literal residue representative it is
degree-factorial times the binomial coefficient. The transpose only restores the moment-row
orientation. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Binomial moment matrix reduced modulo eleven. -/
@[expose] def c22F11BinomialMomentMatrix {k : ℕ} (v : Fin k → ZMod 11) :
    Matrix (Fin k) (Fin k) (ZMod 11) :=
  Matrix.of fun j i => ((v i).val.choose j.val : ZMod 11)

/-- Exact determinant factorization, including the column-factorial
multiplier before transposing to the literal moment-row order. -/
theorem c22F11_binomialMomentMatrix_det_factor {k : ℕ} (v : Fin k → ZMod 11) :
    (Matrix.vandermonde v).det =
      (∏ j : Fin k, (j.val.factorial : ZMod 11)) * (c22F11BinomialMomentMatrix v).det := by
  calc
    _ = (Matrix.of (fun i j : Fin k => (descPochhammer (ZMod 11) j.val).eval (v i))).det :=
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
        (fun j => descPochhammer (ZMod 11) j.val)
        (fun j => descPochhammer_natDegree (ZMod 11) j.val)
        (fun j => monic_descPochhammer (ZMod 11) j.val)
    _ = (Matrix.of (fun i j : Fin k => (j.val.factorial : ZMod 11) *
        (c22F11BinomialMomentMatrix v).transpose i j)).det := by
      apply congrArg (fun A : Matrix (Fin k) (Fin k) (ZMod 11) => A.det)
      ext i j
      change (descPochhammer (ZMod 11) j.val).eval (v i) =
        (j.val.factorial : ZMod 11) * ((v i).val.choose j.val : ZMod 11)
      calc
        _ = (descPochhammer (ZMod 11) j.val).eval ((v i).val : ZMod 11) :=
          congrArg (fun x : ZMod 11 => (descPochhammer (ZMod 11) j.val).eval x)
            (ZMod.natCast_zmod_val (v i)).symm
        _ = ((v i).val.descFactorial j.val : ZMod 11) :=
          descPochhammer_eval_eq_descFactorial (ZMod 11) (v i).val j.val
        _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    _ = _ := by rw [Matrix.det_mul_row, Matrix.det_transpose]

theorem c22F11_binomialMomentMatrix_det_ne_zero {k : ℕ} (v : Fin k → ZMod 11)
    (hDistinct : Function.Injective v) : (c22F11BinomialMomentMatrix v).det ≠ 0 := by
  intro hZero
  have hV : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hDistinct
  apply hV
  rw [c22F11_binomialMomentMatrix_det_factor, hZero, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
