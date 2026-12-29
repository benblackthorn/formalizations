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

theorem retained_39 (z : Fin 4) : Limited z 3 9 := by
  fin_cases z
  · exact checked 4 1 5 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 7 0 6 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 9 1 4 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 6 1 0 (by decide) (by intro n; fin_cases n <;> decide)

theorem retained_48 (z : Fin 4) : Limited z 4 8 := by
  fin_cases z
  · exact checked 4 0 7 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 7 10 7 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 9 7 2 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 6 6 4 (by decide) (by intro n; fin_cases n <;> decide)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
