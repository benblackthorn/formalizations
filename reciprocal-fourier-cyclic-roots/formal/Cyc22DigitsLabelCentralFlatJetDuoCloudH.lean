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

theorem retained_23 (z : Fin 4) : Limited z 2 3 := by
  fin_cases z
  · exact checked 9 7 0 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 2 4 6 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 1 7 4 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 8 7 9 (by decide) (by intro n; fin_cases n <;> decide)

theorem retained_79 (z : Fin 4) : Limited z 7 9 := by
  fin_cases z
  · exact checked 9 0 4 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 2 8 8 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 1 5 0 (by decide) (by intro n; fin_cases n <;> decide)
  · exact checked 8 9 6 (by decide) (by intro n; fin_cases n <;> decide)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
