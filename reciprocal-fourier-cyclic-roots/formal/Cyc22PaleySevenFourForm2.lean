module

public import Cyc22PaleySevenFourMoment1
public import Cyc22PaleySevenFourMoment2
public import Cyc22PaleySevenFourMoment3
public import Cyc22PaleySevenFourMoment4
public import Cyc22PaleySevenFourMoment5
public import Cyc22PaleySevenFourMoment6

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

namespace Six

variable (r : Six)

/-- The identity is uniform in all six formal variables. -/
theorem signed_2 : jet 2 r.up - jet 2 r.down =
    112*(r.power 2-r.power 1^2) := by
  simp only [up,down,square,jet_append,jet_single,
    jet_mix_zero,jet_mix_one,jet_mix_two,
    slot1_0,slot1_1,slot1_2,
    slot2_0,slot2_1,slot2_2,
    slot3_0,slot3_1,slot3_2,
    slot4_0,slot4_1,slot4_2,
    slot5_0,slot5_1,slot5_2,
    slot6_0,slot6_1,slot6_2]
  ring

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
