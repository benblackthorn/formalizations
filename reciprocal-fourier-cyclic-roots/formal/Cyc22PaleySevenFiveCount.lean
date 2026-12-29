module

public import Cyc22PaleySevenFiveBijection

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

/-- The signed column scale is not quotiented by negation. Both
column families and both orders of the row layers occur. -/
theorem majority_five_count (q : C22ProjectiveRoot) :
    ((positiveSites q 7 8).filter (fun p => majority p.1 = 5)).card = 24200 := by
  rw [FiveSide.exactly,Finset.card_image_of_injective _ FiveSide.pair_inj,Finset.card_univ]
  simp [FiveSide.RowID,FiveSide.ColID,F,Fintype.card_prod,ZMod.card]

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
