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

theorem note01A : Verdict tile01 false := by
  apply missed_case (j := 0) (r := (32724,42208))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note01B : Verdict tile01.flip true := by
  apply hit_case (j := 1) (k := (13,true))
    (r := 0) (α := 1) (t := 0) (δ := 8)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note02A : Verdict tile02 false := by
  exact selected_case (by decide)

theorem note02B : Verdict tile02.flip false := by
  apply missed_case (j := 4) (r := (120120,119036))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note03A : Verdict tile03 true := by
  apply hit_case (j := 4) (k := (6,false))
    (r := 0) (α := 1) (t := 0) (δ := 1)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note03B : Verdict tile03.flip false := by
  exact selected_case (by decide)

theorem note04A : Verdict tile04 false := by
  apply missed_case (j := 0) (r := (160924,170408))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note04B : Verdict tile04.flip true := by
  apply hit_case (j := 1) (k := (13,true))
    (r := 0) (α := 1) (t := 2) (δ := 3)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note05A : Verdict tile05 false := by
  apply missed_case (j := 0) (r := (182524,93008))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note05B : Verdict tile05.flip true := by
  apply hit_case (j := 1) (k := (15,false))
    (r := 0) (α := 1) (t := 4) (δ := 9)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note06A : Verdict tile06 false := by
  apply missed_case (j := 0) (r := (182525,93009))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note06B : Verdict tile06.flip true := by
  apply hit_case (j := 1) (k := (14,false))
    (r := 0) (α := 2) (t := 4) (δ := 9)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
