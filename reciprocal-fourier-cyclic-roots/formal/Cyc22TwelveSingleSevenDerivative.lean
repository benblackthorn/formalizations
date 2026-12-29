module

public import Cyc22TwelveSingleSevenQuotient
public import Mathlib.Algebra.Polynomial.Derivative

/-! The residual Wronskian is divisible by the long polynomial but has degree at most four. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {A P Q : Polynomial K}

theorem derivative_divides (h : X*A^2 = X^11*Q + P) :
    A ∣ derivative P * Q - P * derivative Q := by
  have h11 : derivative (X^11 : Polynomial K) = 0 := by
    rw [derivative_X_pow, show ((11 : ℕ) : K) = 0 from CharP.cast_eq_zero K 11,
      map_zero, zero_mul]
  have hd := congrArg (fun W : Polynomial K => derivative W) h
  change derivative (X*A^2) = derivative (X^11*Q + P) at hd
  rw [pow_two, derivative_mul (f := X) (g := A*A), derivative_X,
    derivative_mul (f := A) (g := A), derivative_add,
    derivative_mul (f := X^11) (g := Q), h11] at hd
  refine ⟨(A + 2*X*derivative A)*Q - X*A*derivative Q, ?_⟩
  linear_combination derivative Q * h - Q * hd

theorem wronskian (h : X*A^2 = X^11*Q + P) (ha : 5 ≤ A.natDegree)
    (hp : P.natDegree ≤ 3) (hq : Q.natDegree ≤ 2) :
    derivative P * Q = P * derivative Q := by
  apply sub_eq_zero.mp
  by_contra hn
  have hd := natDegree_le_of_dvd (derivative_divides h) hn
  have h₀ := natDegree_derivative_le P
  have h₁ := natDegree_derivative_le Q
  have h₂ := natDegree_mul_le (p := derivative P) (q := Q)
  have h₃ := natDegree_mul_le (p := P) (q := derivative Q)
  have h₄ := natDegree_sub_le (derivative P * Q) (P * derivative Q)
  omega

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
