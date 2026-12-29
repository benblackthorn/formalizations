module

public import Cyc22DigitsLabelCentralFlatQuadBareOriginal
public import Cyc22DigitsLabelCentralFlatQuadFive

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

theorem front_price (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ flagFront, taggedPrice q f z p) = 48400*f (0,1) := by
  classical
  have he (p : Masks) (h : p ∈ flagFront) : taggedPrice q f z p = f (0,1) := by
    rw [taggedPrice,ite_eq_right (front_not_joint q h),add_zero,(front_actual q h).2.1]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,front_size]; rfl

theorem back_price (q : C22ProjectiveRoot) (f : Tariff) (z : ℤ) :
    (∑ p ∈ flagBack, taggedPrice q f z p) = 48400*f (0,0) := by
  classical
  have he (p : Masks) (h : p ∈ flagBack) : taggedPrice q f z p = f (0,0) := by
    rw [taggedPrice,ite_eq_right (back_not_joint q h),add_zero,(back_actual q h).2.1]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,back_size]; rfl

theorem bare_complete (q : C22ProjectiveRoot) : BareSixCheck q := by
  intro f z
  rw [(bare_iff q).1,Finset.sum_union (bare_iff q).2,front_price,back_price,add_comm]

end Unwind

/-- Includes every actual one-double, one-hole positive placement
with row minority four and column minority five. -/
theorem sector_six (q : C22ProjectiveRoot) : SectorCheck q 6 :=
  six_from_bare (Unwind.bare_complete q)

theorem after_six {q : C22ProjectiveRoot} (seven : SectorCheck q 7) :
    FrontHistogram q ∧ FrontJoint q :=
  after_five (sector_six q) seven

theorem bridge_six {q : C22ProjectiveRoot} (seven : SectorCheck q 7)
    (he : ElevenCounts q) (hb : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) ∧
      (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  bridge_five (sector_six q) seven he hb

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
