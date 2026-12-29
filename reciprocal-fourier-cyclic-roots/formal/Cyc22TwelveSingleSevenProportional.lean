module

public import Cyc22TwelveSingleSevenLeader
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Cancel the true leading coefficient, including the zero residual case; Q need not be monic. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {P Q : Polynomial K}

theorem proportional (hQ : Q ≠ 0) (hp : P.natDegree < 11)
    (hq : Q.natDegree < 11) (h : derivative P * Q = P * derivative Q) :
    ∃ k : K, P = C k * Q := by
  by_cases hz : P = 0
  · exact ⟨0, by rw [map_zero, zero_mul, hz]⟩
  have hd := degree_agrees hz hQ hp hq h
  let k := P.leadingCoeff / Q.leadingCoeff
  have hc : k * Q.leadingCoeff = P.leadingCoeff :=
    div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hQ)
  let W := P - C k * Q
  have hw : derivative W * Q = W * derivative Q := by
    dsimp only [W]
    rw [derivative_sub, derivative_C_mul, sub_mul, h]
    ring
  have hsmall : W.natDegree < 11 := by
    refine (natDegree_sub_le _ _).trans_lt ?_
    have := natDegree_C_mul_le k Q
    omega
  refine ⟨k, sub_eq_zero.mp ?_⟩
  change W = 0
  by_contra hne
  have he := degree_agrees hne hQ hsmall hq hw
  apply leadingCoeff_ne_zero.mpr hne
  rw [← coeff_natDegree, he]
  change (P - C k * Q).coeff Q.natDegree = 0
  rw [coeff_sub, coeff_C_mul, coeff_natDegree, ← hd, coeff_natDegree, hc, sub_self]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
