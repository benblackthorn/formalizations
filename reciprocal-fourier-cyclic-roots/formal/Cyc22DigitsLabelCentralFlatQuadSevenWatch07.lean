module

public import Cyc22DigitsLabelCentralFlatQuadSevenAffirmative

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

theorem note07A : Verdict tile07 true := by
  apply hit_case (j := 5) (k := (2,false))
    (r := 0) (α := 1) (t := 0) (δ := 1)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note07B : Verdict tile07.flip false := by
  exact selected_case (by decide)

theorem note08A : Verdict tile08 true := by
  apply hit_case (j := 5) (k := (2,false))
    (r := 0) (α := 1) (t := 4) (δ := 9)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note08B : Verdict tile08.flip false := by
  exact selected_case (by decide)

theorem note09A : Verdict tile09 false := by
  exact selected_case (by decide)

theorem note09B : Verdict tile09.flip false := by
  apply missed_case (j := 5) (r := (113736,10721))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note10A : Verdict tile10 false := by
  exact selected_case (by decide)

theorem note10B : Verdict tile10.flip false := by
  exact selected_case (by decide)

theorem note11A : Verdict tile11 false := by
  apply missed_case (j := 0) (r := (110124,20608))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note11B : Verdict tile11.flip true := by
  apply hit_case (j := 1) (k := (15,false))
    (r := 0) (α := 1) (t := 9) (δ := 2)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note12A : Verdict tile12 false := by
  apply missed_case (j := 0) (r := (110125,20609))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note12B : Verdict tile12.flip true := by
  apply hit_case (j := 1) (k := (14,false))
    (r := 0) (α := 2) (t := 9) (δ := 2)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
