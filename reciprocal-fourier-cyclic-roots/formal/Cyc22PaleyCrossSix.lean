module

public import Cyc22PaleyCrossAtom

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem cross_six_outer (t u v d : F) :
    shiftFactor 1 5 t u v d + shiftFactor 5 1 t u v d =
      -(5*d*threeVD t u v * shiftedQuadratic t u v d) := by
  unfold shiftFactor crossFactor shiftedQuadratic threeH threeVD
  ring

theorem cross_six_inner (t u v d : F) :
    15 * (shiftFactor 2 4 t u v d + shiftFactor 4 2 t u v d) +
      20 * shiftFactor 3 3 t u v d =
      30*d*threeVD t u v * shiftedQuadratic t u v d := by
  unfold shiftFactor crossFactor shiftedQuadratic threeH threeVD
  ring

/-- These are the actual lower-order relations needed to combine
the middle terms at order six. No division by a second moment. -/
theorem inner_product_eq {a b c d : F} (ha : a ≠ 0)
    (hc : a*c = b*b) (hd : a*d = b*c) : c*c = b*d := by
  apply mul_left_cancel₀ ha
  rw [← mul_assoc,hc,mul_left_comm a b,hd,mul_assoc]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
