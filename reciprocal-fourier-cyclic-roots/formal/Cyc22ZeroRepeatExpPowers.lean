module

public import Cyc22PrimeField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators

export Legendre.Kary.Signed.C22PrimeNewton (F)

/-- Degree-eight polynomial approximation to the exponential entry.
The factors below preserve the five row and five column position labels. -/
@[expose] noncomputable def exp8 (z L : Fin 5 → F) : Matrix (Fin 5) (Fin 5) F[X] :=
  fun i j => ∑ k : Fin 9, C ((z i * L j)^k.val * (k.val.factorial : F)⁻¹) * X^k.val

/-- Matrix of row powers as constant polynomials. -/
@[expose] noncomputable def rowPowers (z : Fin 5 → F) : Matrix (Fin 5) (Fin 9) F[X] :=
  fun i k => C ((z i)^k.val)

/-- Matrix of column powers divided by their factorials. -/
@[expose] noncomputable def columnPowers (L : Fin 5 → F) : Matrix (Fin 9) (Fin 5) F[X] :=
  fun k j => C ((L j)^k.val * (k.val.factorial : F)⁻¹) * X^k.val

theorem exp8_factor (z L : Fin 5 → F) : exp8 z L = rowPowers z * columnPowers L := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [rowPowers, columnPowers, mul_pow, C_mul, mul_assoc]

end RF.CyclicRootRoles.At22.ZeroRepeat
