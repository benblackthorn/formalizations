module

public import Cyc22PaleyBandEightFifthQuotient
import Mathlib.Algebra.Polynomial.Derivative

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial

variable {G P Q : F[X]}

/-- The sign of the last square uses (X¹¹−X)′ = −1, not +1. -/
theorem differential_divisor (he : (G^2-1)*P = fieldPoly*Q) :
    G ∣ derivative P * Q - P * derivative Q - Q^2 := by
  have hd := congrArg (derivative : F[X] → F[X]) he
  rw [pow_two,derivative_mul,map_sub,derivative_mul,derivative_one,
    derivative_mul,d_field] at hd
  refine ⟨2*derivative G*P*Q + G*(derivative P*Q-P*derivative Q),?_⟩
  linear_combination derivative Q * he - Q * hd

theorem differential_degree (hp : P.natDegree = 3) (hq : Q.natDegree = 2) :
    (derivative P * Q - P * derivative Q - Q^2).natDegree ≤ 4 := by
  have hl : (derivative P).natDegree ≤ 2 := by
    exact (natDegree_derivative_le P).trans (by rw [hp])
  have hr : (derivative Q).natDegree ≤ 1 := by
    exact (natDegree_derivative_le Q).trans (by rw [hq])
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le.trans (by omega))
    · exact (natDegree_mul_le.trans (by omega))
  · rw [natDegree_pow,hq]

theorem differential (hg : G.natDegree = 5) (hp : P.natDegree = 3)
    (hq : Q.natDegree = 2) (he : (G^2-1)*P = fieldPoly*Q) :
    derivative P * Q - P * derivative Q - Q^2 = 0 := by
  by_contra hn
  obtain ⟨V,hv⟩ := differential_divisor he
  have hl := differential_degree hp hq
  have hlive : G ≠ 0 := fun h => hn (by rw [hv,h,zero_mul])
  have hright : V ≠ 0 := fun h => hn (by rw [hv,h,mul_zero])
  rw [hv,natDegree_mul hlive hright,hg] at hl
  omega

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
