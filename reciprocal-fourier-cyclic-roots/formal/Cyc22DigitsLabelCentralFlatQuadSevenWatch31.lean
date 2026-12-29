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

theorem note31A : Verdict tile31 false := by
  exact selected_case (by decide)

theorem note31B : Verdict tile31.flip true := by
  apply hit_case (j := 8) (k := (37,true))
    (r := 0) (α := 1) (t := 3) (δ := 5)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note32A : Verdict tile32 false := by
  apply missed_case (j := 8) (r := (10736,62820))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note32B : Verdict tile32.flip false := by
  exact selected_case (by decide)

theorem note33A : Verdict tile33 false := by
  exact selected_case (by decide)

theorem note33B : Verdict tile33.flip false := by
  apply missed_case (j := 8) (r := (61721,11836))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note34A : Verdict tile34 false := by
  apply missed_case (j := 8) (r := (11012,62516))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note34B : Verdict tile34.flip false := by
  exact selected_case (by decide)

theorem note35A : Verdict tile35 false := by
  apply missed_case (j := 8) (r := (12240,61340))
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext ?_ ?_,?_⟩ <;> decide +kernel

theorem note35B : Verdict tile35.flip false := by
  exact selected_case (by decide)

theorem note36A : Verdict tile36 true := by
  apply hit_case (j := 9) (k := (28,false))
    (r := 0) (α := 1) (t := 6) (δ := 9)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem note36B : Verdict tile36.flip false := by
  exact selected_case (by decide)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
