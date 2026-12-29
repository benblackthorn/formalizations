module

public import Cyc22PrimeField
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Lemmas

public section

namespace RF.CyclicRootRoles.At22.Phi11Support

open Polynomial
open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Translating the prime cyclotomic in characteristic eleven gives X^10. -/
theorem taylor_phi11 : (cyclotomic 11 (ZMod 11)).taylor 1 = X^10 := by
  have factor :
      cyclotomic 11 (ZMod 11) * (X - 1) = (X - 1)^11 := by
    rw [cyclotomic_prime_mul_X_sub_one, sub_pow_char, one_pow]
  have unitless : (X - 1 : (ZMod 11)[X]) ≠ 0 := by
    intro e
    have h := congrArg (fun f : (ZMod 11)[X] => f.coeff 1) (sub_eq_zero.mp e)
    simp [coeff_one] at h
  have phi : cyclotomic 11 (ZMod 11) = (X - 1)^10 := by
    apply mul_right_cancel₀ unitless
    rw [factor, ← pow_succ]
  rw [phi, taylor_pow, show (X - 1 : (ZMod 11)[X]) = X - C 1 by simp,
    taylor_X_sub_C]

end RF.CyclicRootRoles.At22.Phi11Support
