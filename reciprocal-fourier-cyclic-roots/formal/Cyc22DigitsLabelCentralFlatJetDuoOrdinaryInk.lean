module

public import Cyc22DigitsLabelCentralFlatJetDuoMeanSplit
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

/-- Three full integer contributions, not three low-order
moment tests. The two signed layers stay on the same keys. -/
theorem upright_terms (x : F) :
    upright.atom x 0+(upright.atom x 2+upright.atom x 9) = 0 := by
  have hl := ZMod.val_lt x
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n at hl ⊢
  interval_cases n <;> decide

theorem upright_clean : upright.Cleanly :=
  core_clean 0 (show Duo 1 (-1) 6 8 {0,2,9} by constructor <;> decide)

theorem upright_silent : upright.Silent := by
  apply (silent_iff_remaining (X := upright) (by decide)).mpr
  intro x
  rw [show upright.N = {0,2,9} by rfl,
    Finset.sum_insert (by decide : (0 : F) ∉ ({2,9} : Keys)),
    Finset.sum_pair (by decide : (2 : F) ≠ 9)]
  exact upright_terms x

/-- Upright basis configuration or its mirror. -/
abbrev ordinary (e : Bool) : DuoPlate := if e then upright.mirror else upright

theorem ordinary_clean (e : Bool) : (ordinary e).Cleanly := by
  cases e
  · exact upright_clean
  exact upright_clean.mirror

theorem ordinary_silent (q : C22ProjectiveRoot) (e : Bool) : (ordinary e).Silent := by
  cases e
  · exact upright_silent
  exact (mirror_silent q upright_clean).mpr upright_silent

theorem ordinary_data (e : Bool) :
    (ordinary e).N = {0,2,9} ∧ (ordinary e).N.card = 3 ∧ (ordinary e).FreeRows ∧
      mean (ordinary e).t = mean (ordinary e).y := by
  cases e <;> decide

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
