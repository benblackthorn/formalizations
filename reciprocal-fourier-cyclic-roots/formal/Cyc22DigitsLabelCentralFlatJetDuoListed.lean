module

public import Cyc22DigitsLabelCentralFlatJetDuoCloudA
public import Cyc22DigitsLabelCentralFlatJetDuoCloudB
public import Cyc22DigitsLabelCentralFlatJetDuoCloudC
public import Cyc22DigitsLabelCentralFlatJetDuoCloudD
public import Cyc22DigitsLabelCentralFlatJetDuoCloudE
public import Cyc22DigitsLabelCentralFlatJetDuoCloudF
public import Cyc22DigitsLabelCentralFlatJetDuoCloudG
public import Cyc22DigitsLabelCentralFlatJetDuoCloudH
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

/-- Explicit list of allowed ordered pairs of gap sites. -/
abbrev Listed (h k : F) :=
  (h = 3 ∧ k = 9) ∨ (h = 4 ∧ k = 8) ∨ (h = 5 ∧ k = 7) ∨ (h = 0 ∧ k = 2) ∨
  (h = 4 ∧ k = 9) ∨ (h = 5 ∧ k = 8) ∨ (h = 6 ∧ k = 7) ∨ (h = 0 ∧ k = 3) ∨
  (h = 5 ∧ k = 9) ∨ (h = 6 ∧ k = 8) ∨ (h = 0 ∧ k = 4) ∨ (h = 6 ∧ k = 9) ∨
  (h = 7 ∧ k = 8) ∨ (h = 0 ∧ k = 5) ∨ (h = 2 ∧ k = 3) ∨ (h = 7 ∧ k = 9)

theorem listed_only (z : Fin 4) (hl : Listed h k) : Limited z h k := by
  rcases hl with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact retained_39 z
  · exact retained_48 z
  · exact retained_57 z
  · exact retained_02 z
  · exact retained_49 z
  · exact retained_58 z
  · exact retained_67 z
  · exact retained_03 z
  · exact retained_59 z
  · exact retained_68 z
  · exact retained_04 z
  · exact retained_69 z
  · exact retained_78 z
  · exact retained_05 z
  · exact retained_23 z
  · exact retained_79 z

/-- Positive representatives one through five modulo negation. -/
abbrev forwards (x : F) := x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5

theorem reflection (r : F) : r ≠ 0 → forwards r ∨ forwards (-r) := by
  have hl := ZMod.val_lt r
  rw [← ZMod.natCast_zmod_val r]
  generalize r.val = n at hl ⊢
  interval_cases n <;> decide

theorem list_at {r : F} (hf : forwards r) (h : F) :
    h ≠ r-h → h ≠ 1 → h ≠ -1 → r-h ≠ 1 → r-h ≠ -1 →
      Listed h (r-h) ∨ Listed (r-h) h := by
  have hl := ZMod.val_lt h
  rw [← ZMod.natCast_zmod_val h]
  generalize h.val = n at hl ⊢
  let listedDec (x y : F) : Decidable (Listed x y) := by
    unfold Listed
    infer_instance
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> interval_cases n <;> decide

theorem admitted (m : Duo 1 (-1) h k N) (hp : forwards (h+k)) :
    Listed h k ∨ Listed k h := by
  have he := list_at hp h
  rw [add_sub_cancel_left] at he
  exact he m.hk m.uh.symm m.vh.symm m.uk.symm m.vk.symm

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
