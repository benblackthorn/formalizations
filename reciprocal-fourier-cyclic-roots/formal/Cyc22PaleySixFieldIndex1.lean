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

theorem jet_one_0 : jet 0 r.one = 5 := by
  simp only [jet,one,readAt]
  ring

theorem jet_one_1 : jet 1 r.one = r.power 1 := by
  simp only [jet,one,readAt,power]
  ring

theorem jet_one_2 : jet 2 r.one = r.power 2 := by
  simp only [jet,one,readAt,power]
  ring

theorem jet_one_3 : jet 3 r.one = r.power 3 := by
  simp only [jet,one,readAt,power]
  ring

theorem jet_one_4 : jet 4 r.one = r.power 4 := by
  simp only [jet,one,readAt,power]
  ring

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
