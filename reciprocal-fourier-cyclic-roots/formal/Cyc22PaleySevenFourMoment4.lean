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

theorem slot4_0 : jet 0 r.w4 = 15 := by
  simp only [w4,jet_append,jet_mix_zero,jet_single,Five.jet_four_0,Five.jet_three_0]
  ring

theorem slot4_1 : jet 1 r.w4 = 10*r.power 1 := by
  simp only [w4,jet_append,jet_mix_one,jet_single,Five.jet_four_1,Five.jet_three_0,
    Five.jet_three_1,power]
  ring

theorem slot4_2 : jet 2 r.w4 = 6*r.power 1^2+4*r.power 2 := by
  simp only [w4,jet_append,jet_mix_two,jet_single,Five.jet_four_2,Five.jet_three_0,
    Five.jet_three_1,Five.jet_three_2,power]
  ring

theorem slot4_3 : jet 3 r.w4 = 3*r.power 1^3+9*r.power 1*r.power 2-2*r.power 3 := by
  simp only [w4,jet_append,jet_mix_three,jet_single,Five.jet_four_3,Five.jet_three_0,
    Five.jet_three_1,Five.jet_three_2,Five.jet_three_3,power]
  ring

theorem slot4_4 : jet 4 r.w4 =
    r.power 1^4+12*r.power 1^2*r.power 2-4*r.power 1*r.power 3+3*r.power 2^2-2*r.power 4 := by
  simp only [w4,jet_append,jet_mix_four,jet_single,Five.jet_four_4,Five.jet_three_0,
    Five.jet_three_1,Five.jet_three_2,Five.jet_three_3,Five.jet_three_4,power]
  ring

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
