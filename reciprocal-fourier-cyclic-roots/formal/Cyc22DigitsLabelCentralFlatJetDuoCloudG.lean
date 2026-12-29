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

theorem retained_78 (z : Fin 4) : Limited z 7 8 := by
  fin_cases z
  · exact checked 5 1 10 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 6 7 5 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 3 8 0 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 2 7 4 (by decide) (by intro n; fin_cases n <;> decide)

theorem retained_05 (z : Fin 4) : Limited z 0 5 := by
  fin_cases z
  · exact checked 9 6 10 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 2 3 0 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 1 2 5 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 8 1 7 (by decide) (by intro n; fin_cases n <;> decide)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
