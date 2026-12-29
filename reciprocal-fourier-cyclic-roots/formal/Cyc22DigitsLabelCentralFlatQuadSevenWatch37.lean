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

theorem note37A : Verdict tile37 true := by
  apply hit_case (j := 9) (k := (29,false))
    (r := 0) (α := 1) (t := 6) (δ := 9)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note37B : Verdict tile37.flip false := by
  exact selected_case (by decide)

theorem note38A : Verdict tile38 false := by
  exact selected_case (by decide)

theorem note38B : Verdict tile38.flip true := by
  apply hit_case (j := 9) (k := (30,true))
    (r := 0) (α := 1) (t := 6) (δ := 9)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note39A : Verdict tile39 false := by
  exact selected_case (by decide)

theorem note39B : Verdict tile39.flip false := by
  apply missed_case (j := 9) (r := (18516,40612))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem noteAA : Verdict tileA false := by
  exact selected_case (by decide)

theorem noteAB : Verdict tileA.flip false := by
  exact selected_case (by decide)

theorem noteBA : Verdict tileB false := by
  exact selected_case (by decide)

theorem noteBB : Verdict tileB.flip false := by
  exact selected_case (by decide)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
