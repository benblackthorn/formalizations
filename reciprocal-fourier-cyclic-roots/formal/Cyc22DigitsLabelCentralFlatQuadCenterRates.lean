module

public import Cyc22DigitsLabelCentralFlatQuadTenSigns

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

/-- Five ratios for the quadratic moment calculation. -/
abbrev ratioQ : Fin 5 → F := ![1,9,0,6,6]
/-- Five ratios for the cubic moment calculation. -/
abbrev ratioU : Fin 5 → F := ![1,4,0,9,9]

theorem mean_coeffs (i : Fin 5) :
    rateT (flags i) 1 tilt ≠ 0 ∧ rateY (flags i) 1 tilt = -rateT (flags i) 1 tilt := by
  rw [rateT_eq _ _ (show 1 ≤ 3 by decide),rateY_eq _ _ (show 1 ≤ 3 by decide)]
  fin_cases i <;> decide +kernel

theorem radius_coeffs (i : Fin 5) (hi : i ≠ 2) :
    rateT (flags i) 2 tilt2 ≠ 0 ∧
    rateY (flags i) 2 tilt2 = -(ratioQ i * rateT (flags i) 2 tilt2) := by
  rw [rateT_eq _ _ (show 2 ≤ 3 by decide),rateY_eq _ _ (show 2 ≤ 3 by decide)]
  revert hi
  fin_cases i <;> decide +kernel

theorem radius_wall :
    rateY (flags 2) 2 tilt2 ≠ 0 ∧ rateT (flags 2) 2 tilt2 = 0 := by
  rw [rateT_eq _ _ (show 2 ≤ 3 by decide),rateY_eq _ _ (show 2 ≤ 3 by decide)]
  decide +kernel

theorem cubic_coeffs (i : Fin 5) (hi : i ≠ 2) :
    rateT (flags i) 3 tilt3 ≠ 0 ∧
    rateY (flags i) 3 tilt3 = -(ratioU i * rateT (flags i) 3 tilt3) := by
  rw [rateT_eq _ _ (show 3 ≤ 3 by decide),rateY_eq _ _ (show 3 ≤ 3 by decide)]
  revert hi
  fin_cases i <;> decide +kernel

theorem solve_rate {x y a b r : F} (h : x*a + y*b = 0) (ha : a ≠ 0)
    (hb : b = -(r*a)) : x = r*y := by
  apply mul_right_cancel₀ ha
  apply sub_eq_zero.mp
  calc
    _ = x*a + y*b := by rw [hb]; ring
    _ = 0 := h

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
