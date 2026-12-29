module

public import Cyc22TwelveSingleSevenDerivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic

/-! Below the characteristic, equal logarithmic derivatives force equal degrees for nonzero
  polynomials. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {P Q : Polynomial K}

theorem euler_bound (P : Polynomial K) :
    (X * derivative P).natDegree ≤ P.natDegree := by
  by_cases h : P.natDegree = 0
  · obtain ⟨v,hv⟩ := natDegree_eq_zero.mp h
    rw [← hv, derivative_C, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have := natDegree_derivative_le P
    omega

theorem euler_top (P : Polynomial K) :
    (X * derivative P).coeff P.natDegree = P.leadingCoeff * (P.natDegree : K) := by
  rw [← coeff_natDegree]
  generalize P.natDegree = n
  cases n with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, mul_zero]
  | succ m => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem degree_agrees (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hp : P.natDegree < 11) (hq : Q.natDegree < 11)
    (h : derivative P * Q = P * derivative Q) : P.natDegree = Q.natDegree := by
  have he : (X * derivative P) * Q = P * (X * derivative Q) := by
    rw [mul_assoc, h, mul_left_comm]
  have hc := congrArg (fun W : Polynomial K => W.coeff (P.natDegree + Q.natDegree)) he
  change ((X * derivative P)*Q).coeff (P.natDegree + Q.natDegree) =
    (P*(X * derivative Q)).coeff (P.natDegree + Q.natDegree) at hc
  rw [coeff_mul_add_eq_of_natDegree_le (euler_bound P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_bound Q),
    euler_top, euler_top, coeff_natDegree, coeff_natDegree] at hc
  have heq : (P.natDegree : K) = (Q.natDegree : K) := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQ))
    calc
      _ = (P.leadingCoeff * (P.natDegree : K)) * Q.leadingCoeff := by ring
      _ = _ := hc
      _ = _ := by ring
  have hc' := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at hc'

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
