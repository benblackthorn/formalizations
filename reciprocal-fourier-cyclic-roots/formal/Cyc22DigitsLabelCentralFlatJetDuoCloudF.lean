module

public import Cyc22DigitsLabelCentralFlatJetDuoCloud

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem retained_04 (z : Fin 4) : Limited z 0 4 := by
  fin_cases z
  · exact checked 5 10 4 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 6 5 2 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 3 9 6 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 2 6 3 (by decide) (by intro n; fin_cases n <;> decide)

theorem retained_69 (z : Fin 4) : Limited z 6 9 := by
  fin_cases z
  · exact checked 5 8 9 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 6 3 10 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 3 10 1 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 2 5 2 (by decide) (by intro n; fin_cases n <;> decide)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
