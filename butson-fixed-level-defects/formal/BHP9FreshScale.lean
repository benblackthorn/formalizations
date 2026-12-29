module

public import BHP9FreshOrder

import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Basic.Complex.Basic

public section

namespace BHP9.Fresh.Scan
open BHP9.Packing (rays)
open scoped Matrix ComplexConjugate

theorem large_eq (xs : List Unit12) :
    large xs = (6:ℂ)^xs.length • original xs := by
  induction xs with
  | nil =>
    change (1:Mat) = (6:ℂ)^0 • (1:Mat)
    simp
  | cons u xs ih =>
    change ((6:ℂ) • basic u) * large xs =
      (6:ℂ)^(xs.length+1) • (basic u * original xs)
    rw [ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ]

theorem six_pow (X : Mat) (n : ℕ) :
    ((6:ℂ) • X)^n = (6:ℂ)^n • X^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pow_succ (6:ℂ), pow_succ X]

theorem active_eq (u : Unit12) : active (D u) = (6:ℂ)^4 • active (basic u) := by
  change active ((6:ℂ) • basic u) = _
  unfold active
  rw [six_pow, Matrix.conjTranspose_smul, Complex.star_def, map_pow, Complex.conj_ofNat,
    smul_sub]

theorem push_eq (n : ℕ) (X Y : Mat) :
    push ((6:ℂ)^n • X) ((6:ℂ)^4 • Y) = (6:ℂ)^(4+2*n) • push X Y := by
  simp only [push, Matrix.conjTranspose_smul, Complex.star_def, map_pow, Complex.conj_ofNat,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  apply congrArg (fun a : ℂ => a • (X*Y*Xᴴ))
  rw [pow_add, Nat.mul_comm 2 n, pow_mul]
  ring

end BHP9.Fresh.Scan
