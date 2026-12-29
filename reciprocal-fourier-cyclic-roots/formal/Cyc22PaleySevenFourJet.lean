module

public import Cyc22PaleySevenFourBands

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField (read_add)

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField (view_add)

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField (view_left)

theorem jet_mix_zero (v u : List F) :
    jet 0 (mix v u) = jet 0 u * jet 0 v := by
  have h (x y : F) : (x+y)^0 = x^0*y^0 := by ring
  simp only [jet,read_mix,h,view_product]

theorem jet_mix_one (v u : List F) :
    jet 1 (mix v u) = jet 1 u * jet 0 v + jet 0 u * jet 1 v := by
  have h (x y : F) : (x+y)^1 = x^1*y^0 + x^0*y^1 := by ring
  simp only [jet,read_mix,h,view_add,view_product]

theorem jet_mix_three (v u : List F) :
    jet 3 (mix v u) =
      jet 3 u * jet 0 v + 3 * (jet 2 u * jet 1 v) +
      3 * (jet 1 u * jet 2 v) + jet 0 u * jet 3 v := by
  have h (x y : F) : (x+y)^3 = x^3*y^0 + 3*(x^2*y^1) + 3*(x^1*y^2) + x^0*y^3 := by ring
  simp only [jet,read_mix,h,view_add,view_left,view_product]

theorem jet_single (n : ℕ) (x : F) : jet n [x] = x^n := by simp [jet,readAt]

namespace Six

/-- Nth power sum of the five original sites and the added site. -/
@[expose] def power (r : Six) (n : ℕ) := r.v.power n + r.x^n

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
