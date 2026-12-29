module

public import Cyc22DigitsLabelCentralFlatJetDuoTagInk
import Mathlib.Tactic.IntervalCases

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

/-- For every coefficient of this ordered tag, the complete
integer convolution at the three selected signs sums to zero. -/
theorem oblique_row_1 : (oblique 1).ApertureRow := by
  intro x
  rw [← ZMod.natCast_zmod_val x]
  have hl := ZMod.val_lt x
  generalize x.val = n at hl ⊢
  interval_cases n <;> decide

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
