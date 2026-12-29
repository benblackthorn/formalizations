module

public import Cyc22DigitsLabelCentralFlatJetDuoExactInk
import Mathlib.Tactic.IntervalCases

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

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

/-- M: all eleven integer coefficient positions, with the
second triple negated and the two signed poles kept. -/
theorem fullM (x : F) :
    (basisPlate 0).atom x 1+(basisPlate 0).atom x (-1) = 0 := by
  have hl := ZMod.val_lt x
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n at hl ⊢
  interval_cases n <;> decide

theorem silentM : (basisPlate 0).Silent := by
  apply (silent_iff_remaining (basis_apart 0)).mpr
  intro x
  rw [basis_negative,poles,Finset.sum_pair (by decide : (1 : F) ≠ -1)]
  exact fullM x

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
