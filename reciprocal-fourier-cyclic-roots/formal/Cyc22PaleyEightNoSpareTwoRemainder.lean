module

public import Cyc22PaleyEightNoSpareTwoLeading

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

set_option maxHeartbeats 900000 in
/-- Explicit integer lift of the sole reduction modulo eleven after
substituting the first two symmetric functions. -/
theorem reduce_five (H t j r : F) :
    fifthForm H t (2*t-r) (7*H-r*(2*t-r)) (j-r*(7*H-r*(2*t-r))) =
      5*r^4+t*r^3+2*H*r^2+(8*t^3-j)*r+6*t^4+9*t^2*H := by
  unfold fifthForm
  linear_combination
    (-3*j*t + 24*j*r - 7*t^4 + 34*t^3*r - 428*t^2*H + 14*t^2*r^2 -
      362*t*H*r + 13*t*r^3 + 962*H^2 + 73*H*r^2 - 14*r^4) *
      (by decide : (11:F) = 0)

variable {H t s p j k c d r : F}

/-- Subtract five times the actual missing-key equation, not an
arbitrary fourth-degree relation. -/
theorem Omission.remainder (m : Omission H t s p j k r)
    (a : s = 2*t) (b : p = 7*H) :
    (8*t^3+4*j)*r+6*t^4+9*t^2*H-5*k = 0 := by
  have u := m.major
  have v := m.root
  rw [a,b,reduce_five] at u
  rw [a,b,quart] at v
  linear_combination u - 5*v - (t*r^3-3*H*r^2)*(by decide : (11:F) = 0)

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
