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

theorem slot3_0 : jet 0 r.w3 = 20 := by
  simp only [w3,jet_append,jet_mix_zero,jet_single,Five.jet_three_0,Five.jet_two_0]
  ring

theorem slot3_1 : jet 1 r.w3 = 10*r.power 1 := by
  simp only [w3,jet_append,jet_mix_one,jet_single,Five.jet_three_1,Five.jet_two_0,
    Five.jet_two_1,power]
  ring

theorem slot3_2 : jet 2 r.w3 = 4*r.power 1^2+6*r.power 2 := by
  simp only [w3,jet_append,jet_mix_two,jet_single,Five.jet_three_2,Five.jet_two_0,
    Five.jet_two_1,Five.jet_two_2,power]
  ring

theorem slot3_3 : jet 3 r.w3 = r.power 1^3+9*r.power 1*r.power 2 := by
  simp only [w3,jet_append,jet_mix_three,jet_single,Five.jet_three_3,Five.jet_two_0,
    Five.jet_two_1,Five.jet_two_2,Five.jet_two_3,power]
  ring

theorem slot3_4 : jet 4 r.w3 =
    6*r.power 1^2*r.power 2+4*r.power 1*r.power 3+6*r.power 2^2-6*r.power 4 := by
  simp only [w3,jet_append,jet_mix_four,jet_single,Five.jet_three_4,Five.jet_two_0,
    Five.jet_two_1,Five.jet_two_2,Five.jet_two_3,Five.jet_two_4,power]
  ring

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
