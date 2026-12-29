module

public import Cyc22PaleyEightNoSpareRepeatReadings

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

variable {Q : Keys} {z w : F} {t v : Quartet}

theorem Omit.column (i : Omit Q z t) :
    z = moment Q 1 + 4*phase t := by linear_combination -i.first

/-- The quadratic coefficient in s cancels in characteristic eleven.
In particular no particular omitted row has to be nonzero. -/
theorem Omit.affine (i : Omit Q z t)
    (g : third (phase t) (Repeated.square t) = 0) :
    2+63*(moment Q 2-(moment Q 1)^2)-504*moment Q 1*phase t = 0 := by
  rw [third,i.square,i.column] at g
  linear_combination g + 114*(phase t)^2*(by decide : (11:F) = 0)

theorem front (i : Omit Q z t) (j : Omit Q w v) (d : phase t ≠ phase v)
    (g : third (phase t) (Repeated.square t) = 0)
    (h : third (phase v) (Repeated.square v) = 0) :
    moment Q 1 = 0 ∧ moment Q 2 = 8 := by
  have a := i.affine g
  have b := j.affine h
  have r : moment Q 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (504:F) ≠ 0) (sub_ne_zero.mpr d))
    linear_combination b - a
  refine ⟨r,?_⟩
  rw [r] at a
  apply mul_left_cancel₀ (by decide : (63:F) ≠ 0)
  linear_combination a - 46*(by decide : (11:F) = 0)

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
