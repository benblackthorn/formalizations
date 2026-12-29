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

theorem retained_49 (z : Fin 4) : Limited z 4 9 := by
  fin_cases z
  · exact checked 8 3 1 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 3 10 5 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 7 8 10 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 1 1 2 (by decide) (by intro n; fin_cases n <;> decide)

theorem retained_58 (z : Fin 4) : Limited z 5 8 := by
  fin_cases z
  · exact checked 8 0 2 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 3 7 0 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 7 4 9 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 1 5 4 (by decide) (by intro n; fin_cases n <;> decide)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
