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

theorem note13A : Verdict tile13 false := by
  exact selected_case (by decide)

theorem note13B : Verdict tile13.flip true := by
  apply hit_case (j := 5) (k := (6,false))
    (r := 0) (α := 1) (t := 1) (δ := 1)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note14A : Verdict tile14 false := by
  apply missed_case (j := 0) (r := (35824,39108))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note14B : Verdict tile14.flip true := by
  apply hit_case (j := 1) (k := (0,true))
    (r := 0) (α := 1) (t := 0) (δ := 7)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note15A : Verdict tile15 true := by
  apply hit_case (j := 0) (k := (11,true))
    (r := 0) (α := 6) (t := 1) (δ := 6)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note15B : Verdict tile15.flip false := by
  apply missed_case (j := 1) (r := (110225,20509))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note16A : Verdict tile16 true := by
  apply hit_case (j := 0) (k := (10,true))
    (r := 0) (α := 1) (t := 1) (δ := 6)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note16B : Verdict tile16.flip false := by
  apply missed_case (j := 1) (r := (110224,20508))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note17A : Verdict tile17 false := by
  apply missed_case (j := 8) (r := (61836,11720))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note17B : Verdict tile17.flip false := by
  exact selected_case (by decide)

theorem note18A : Verdict tile18 true := by
  apply hit_case (j := 8) (k := (37,true))
    (r := 0) (α := 1) (t := 5) (δ := 3)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note18B : Verdict tile18.flip false := by
  exact selected_case (by decide)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
