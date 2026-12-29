module

public import Cyc22PaleySixFieldVieta

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

variable (r : Five) (q : C22ProjectiveRoot)

theorem wave_one : readAt (capWave q) r.one = r.sym1 (capWave q) := by
  simp only [readAt,one,sym1]
  ring

theorem wave_two : readAt (capWave q) r.two = r.sym2 (capWave q) := by
  simp only [readAt,two,capWave_add,sym2]
  ring

theorem wave_three : readAt (capWave q) r.three = r.sym3 (capWave q) := by
  simp only [readAt,three,capWave_add,sym3]
  ring

theorem wave_four : readAt (capWave q) r.four = r.sym4 (capWave q) := by
  simp only [readAt,four,capWave_add,sym4]
  ring

theorem wave_five : readAt (capWave q) r.five = r.sym5 (capWave q) := by
  simp only [readAt,five,capWave_add,sym5]
  ring

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
