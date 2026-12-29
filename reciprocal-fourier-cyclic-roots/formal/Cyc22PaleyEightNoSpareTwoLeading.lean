module

public import Cyc22PaleyEightNoSpareTwoOmit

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

namespace TwoCut

open FiveCut FourCut

variable {H t s p j k c d r : F}

theorem Omission.affine (m : Omission H t s p j k r) :
    2*s^2-2*p-4*s*t-8*H+(-2*s+4*t)*r = 0 := by
  have u := m.minor
  unfold cubicForm at u
  linear_combination u

/-- Two distinct omitted keys suffice. No division by t or by
a coefficient of the as-yet unknown quartic occurs. -/
theorem Omission.front (l : Omission H t s p j k c) (r : Omission H t s p j k d)
    (n : c ≠ d) : s = 2*t ∧ p = 7*H := by
  have u := l.affine
  have v := r.affine
  have a : s = 2*t := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:F) ≠ 0) (sub_ne_zero.mpr n))
    linear_combination v - u
  refine ⟨a,?_⟩
  rw [a] at u
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  linear_combination -u - 2*H*(by decide : (11:F) = 0)

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
