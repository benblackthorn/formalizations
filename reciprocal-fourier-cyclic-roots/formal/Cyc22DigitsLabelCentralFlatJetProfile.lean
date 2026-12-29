module

import Cyc22DigitsLabelCentralFlatQuadUnwind
public import Cyc22DigitsLabelCentralFlatJetSlideHigh

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- No division. All six moments are those of the actual
integer row reduced by the scalar pairing. -/
structure Profile (a : CoeffRow) (k r s t : F) : Prop where
  zero : sample a 0 = 0
  one : sample a 1 = 0
  two : sample a 2 = 0
  three : sample a 3 = k
  four : sample a 4 = 4*r*k
  five : 4*sample a 5 = k*(40*r^2 + 5*s)
  six : 2*sample a 6 = k*(40*r^3 + 15*r*s + 6*t)

/-- Orbit of a label triple at the three supplied residue coordinates. -/
abbrev rowAt (y z : Labels) := orbit y (z 0) (z 1) (z 2)

theorem row_sample (y z : Labels) (j : ℕ) :
    sample (rowAt y z) j =
      pw (slid (pos (centred y) (centred z)) (phase y z)) j -
        pw (slid (negs (centred y) (centred z)) (phase y z)) j := by
  rw [← slide_pos,← slide_negs,sample,rowAt,orbit_at]; rfl

theorem row_profile (y z : Labels) :
    Profile (rowAt y z) (3*vdm y*vdm z) (phase y z)
      (sqr y*sqr z) (cub y*cub z) := by
  have h := full_cycles y z
  constructor <;> rw [row_sample]
  · simp only [pw,pow_zero,sub_self]
  · exact h.shift_one _
  · exact h.shift_two _
  · exact h.shift_three _
  · exact h.shift_four _
  · exact h.shift_five _
  · exact h.shift_six _

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
