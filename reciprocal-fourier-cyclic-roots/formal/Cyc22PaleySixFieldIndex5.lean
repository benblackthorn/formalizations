module

public import Cyc22PaleySixFieldFive

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

variable (r : Five)

theorem jet_five_0 : jet 0 r.five = 1 := by
  simp only [jet,five,readAt]
  ring

theorem jet_five_1 : jet 1 r.five = r.power 1 := by
  simp only [jet,five,readAt,power]
  ring

theorem jet_five_2 : jet 2 r.five = r.power 1^2 := by
  simp only [jet,five,readAt,power]
  ring

theorem jet_five_3 : jet 3 r.five = r.power 1^3 := by
  simp only [jet,five,readAt,power]
  ring

theorem jet_five_4 : jet 4 r.five = r.power 1^4 := by
  simp only [jet,five,readAt,power]
  ring

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
