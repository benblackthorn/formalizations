module

public import Cyc22DigitsLabelCentralFlatJetDuoRatesRead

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

theorem slope_gate {z : Fin 4} (m : Duo 1 (-1) h k N) (hc : N.card = 3)
    (he : (core z 1 (-1) h k N).Silent) :
    h+k ≠ 0 ∧ (rise z h k).det ≠ 0 ∧
      (rise z h k).cell h k (∑ x ∈ N, x) = N ∧
      raw N h k 0 = 0 ∧ raw N h k 2 = (rise z h k).beta*raw N h k 1 := by
  have e := rates_read m he
  have hd := e.regular hc m
  exact ⟨fun h => hd (zero_sum_holes h),hd,e.complete hc m,e.base,e.second⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
