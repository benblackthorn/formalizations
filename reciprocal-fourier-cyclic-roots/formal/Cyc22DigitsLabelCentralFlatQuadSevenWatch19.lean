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

theorem note19A : Verdict tile19 false := by
  exact selected_case (by decide)

theorem note19B : Verdict tile19.flip true := by
  apply hit_case (j := 8) (k := (36,false))
    (r := 0) (α := 1) (t := 5) (δ := 3)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note20A : Verdict tile20 false := by
  exact selected_case (by decide)

theorem note20B : Verdict tile20.flip true := by
  apply hit_case (j := 8) (k := (35,false))
    (r := 0) (α := 2) (t := 5) (δ := 3)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note21A : Verdict tile21 false := by
  exact selected_case (by decide)

theorem note21B : Verdict tile21.flip false := by
  apply missed_case (j := 8) (r := (12416,61112))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note22A : Verdict tile22 false := by
  apply missed_case (j := 8) (r := (12212,61316))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note22B : Verdict tile22.flip false := by
  exact selected_case (by decide)

theorem note23A : Verdict tile23 false := by
  apply missed_case (j := 8) (r := (10720,62836))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note23B : Verdict tile23.flip false := by
  exact selected_case (by decide)

theorem note24A : Verdict tile24 false := by
  exact selected_case (by decide)

theorem note24B : Verdict tile24.flip false := by
  apply missed_case (j := 8) (r := (62040,11540))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
