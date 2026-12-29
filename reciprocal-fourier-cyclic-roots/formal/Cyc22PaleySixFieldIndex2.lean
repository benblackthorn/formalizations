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

theorem jet_two_0 : jet 0 r.two = 10 := by
  simp only [jet,two,readAt]
  ring

theorem jet_two_1 : jet 1 r.two = 4*r.power 1 := by
  simp only [jet,two,readAt,power]
  ring

theorem jet_two_2 : jet 2 r.two = r.power 1^2+3*r.power 2 := by
  simp only [jet,two,readAt,power]
  ring

theorem jet_two_3 : jet 3 r.two = 3*r.power 1*r.power 2+r.power 3 := by
  simp only [jet,two,readAt,power]
  ring

theorem jet_two_4 : jet 4 r.two = 4*r.power 1*r.power 3+3*r.power 2^2-3*r.power 4 := by
  simp only [jet,two,readAt,power]
  ring

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
