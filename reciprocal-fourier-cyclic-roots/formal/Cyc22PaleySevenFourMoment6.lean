module

public import Cyc22PaleySevenFourJet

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

theorem slot6_0 : jet 0 r.w6 = 1 := by
  simp only [w6,jet_mix_zero,jet_single,Five.jet_five_0]
  ring

theorem slot6_1 : jet 1 r.w6 = r.power 1 := by
  simp only [w6,jet_mix_one,jet_single,Five.jet_five_0,Five.jet_five_1,power]
  ring

theorem slot6_2 : jet 2 r.w6 = r.power 1^2 := by
  simp only [w6,jet_mix_two,jet_single,Five.jet_five_0,Five.jet_five_1,Five.jet_five_2,
    power]
  ring

theorem slot6_3 : jet 3 r.w6 = r.power 1^3 := by
  simp only [w6,jet_mix_three,jet_single,Five.jet_five_0,Five.jet_five_1,
    Five.jet_five_2,Five.jet_five_3,power]
  ring

theorem slot6_4 : jet 4 r.w6 = r.power 1^4 := by
  simp only [w6,jet_mix_four,jet_single,Five.jet_five_0,Five.jet_five_1,
    Five.jet_five_2,Five.jet_five_3,Five.jet_five_4,power]
  ring

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
