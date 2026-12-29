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

theorem slot1_0 : jet 0 r.w1 = 6 := by
  simp only [w1,jet_append,jet_single,Five.jet_one_0]
  ring

theorem slot1_1 : jet 1 r.w1 = r.power 1 := by
  simp only [w1,jet_append,jet_single,Five.jet_one_1,power]

theorem slot1_2 : jet 2 r.w1 = r.power 2 := by
  simp only [w1,jet_append,jet_single,Five.jet_one_2,power]

theorem slot1_3 : jet 3 r.w1 = r.power 3 := by
  simp only [w1,jet_append,jet_single,Five.jet_one_3,power]

theorem slot1_4 : jet 4 r.w1 = r.power 4 := by
  simp only [w1,jet_append,jet_single,Five.jet_one_4,power]

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
