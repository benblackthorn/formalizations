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

theorem jet_four_0 : jet 0 r.four = 5 := by
  simp only [jet,four,readAt]
  ring

theorem jet_four_1 : jet 1 r.four = 4*r.power 1 := by
  simp only [jet,four,readAt,power]
  ring

theorem jet_four_2 : jet 2 r.four = 3*r.power 1^2+r.power 2 := by
  simp only [jet,four,readAt,power]
  ring

theorem jet_four_3 : jet 3 r.four = 2*r.power 1^3+3*r.power 1*r.power 2-r.power 3 := by
  simp only [jet,four,readAt,power]
  ring

theorem jet_four_4 : jet 4 r.four =
    r.power 1^4+6*r.power 1^2*r.power 2-4*r.power 1*r.power 3+r.power 4 := by
  simp only [jet,four,readAt,power]
  ring

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
