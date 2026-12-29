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

theorem note25A : Verdict tile25 false := by
  exact selected_case (by decide)

theorem note25B : Verdict tile25.flip false := by
  exact selected_case (by decide)

theorem note26A : Verdict tile26 false := by
  exact selected_case (by decide)

theorem note26B : Verdict tile26.flip false := by
  exact selected_case (by decide)

theorem note27A : Verdict tile27 false := by
  exact selected_case (by decide)

theorem note27B : Verdict tile27.flip false := by
  exact selected_case (by decide)

theorem note28A : Verdict tile28 false := by
  exact selected_case (by decide)

theorem note28B : Verdict tile28.flip false := by
  exact selected_case (by decide)

theorem note29A : Verdict tile29 true := by
  apply hit_case (j := 8) (k := (35,false))
    (r := 0) (α := 1) (t := 3) (δ := 5)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note29B : Verdict tile29.flip false := by
  exact selected_case (by decide)

theorem note30A : Verdict tile30 true := by
  apply hit_case (j := 8) (k := (36,false))
    (r := 0) (α := 1) (t := 3) (δ := 5)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note30B : Verdict tile30.flip false := by
  exact selected_case (by decide)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
