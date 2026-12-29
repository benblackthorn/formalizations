module

public import Cyc22BandEightConstantWeightedBridge

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

noncomputable section

namespace BandEight.ConstantRows

attribute [local instance] primeFact

/-- The actual omitted keys are centered using their own mean; the same
translation must be applied to the minority row keys. -/
theorem centered_omission_sum (Z : Finset K) (hZ : Z.card = 5) :
    (∑ z ∈ Z, (z - (∑ x ∈ Z, x)/5)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, hZ, nsmul_eq_mul]
  field_simp [show (5 : K) ≠ 0 by decide]; ring

/-- The weighted grade two of the literal paired main determinant.
The first contribution is the centered five-node alternant, the second
the shifted two-node alternant, and the M0 term is the constant part. -/
@[expose] def OppositeFrame.gradeTwo {V : Shore} (w : OppositeFrame V)
    (delta y A : K) : K :=
  ((-A+delta^2-y^2)/2)*w.m 2 +
    (w.s*y^2/3)*w.m 1 + (y^2*(w.s^2-4*w.p)/6)*w.m 0

theorem row_e2_of_grade_two {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (delta y A : K)
    (hz : (originalOppositeFrame hV).gradeTwo delta y A = 0) :
    A = delta^2-y^2 := by
  let w := originalOppositeFrame hV
  obtain ⟨m0, m1, m2, _, _⟩ := w.moments
  have hv : w.v ≠ 0 := by
    intro z
    have nz : ((w.s^2-w.p)*w.v) ≠ 0 := w.scale_ne
    exact nz (by rw [z, mul_zero])
  change ((-A+delta^2-y^2)/2)*w.m 2 +
    (w.s*y^2/3)*w.m 1 + (y^2*(w.s^2-4*w.p)/6)*w.m 0 = 0 at hz
  rw [m0, m1, m2, mul_zero, mul_zero, add_zero, add_zero] at hz
  have h := (mul_eq_zero.mp hz).resolve_right hv
  rw [div_eq_mul_inv] at h
  have eq := (mul_eq_zero.mp h).resolve_right (inv_ne_zero (by decide : (2 : K) ≠ 0))
  linear_combination -eq

theorem row_coordinates_of_grade_two {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (delta y A p2 : K) (newton : p2 = -2*A)
    (hz : (originalOppositeFrame hV).gradeTwo delta y A = 0) :
    A = delta^2-y^2 ∧ p2 = 2*(y^2-delta^2) := by
  have e := row_e2_of_grade_two hV delta y A hz
  exact ⟨e, by rw [newton, e]; ring⟩

end BandEight.ConstantRows

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
