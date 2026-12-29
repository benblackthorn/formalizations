module

public import Cyc22DigitsLabelCentralFlatFoldSpots
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- These are explicit sufficient scalar pairs. They are not a
lookup table of Fourier ranks or physical masks. -/
@[expose] def startAt (i : Fin 6) : F :=
  match i.val with
  | 0 => 7
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | _ => 7

/-- Reflected endpoint of the indexed starting site. -/
abbrev endAt (i : Fin 6) := 1-startAt i

/-- Residue sum distinct from the cardinality and its successor in the field. -/
abbrev GoodSum (C : Keys) :=
  (∑ i ∈ C, i) ≠ (C.card : F) ∧ (∑ i ∈ C, i) ≠ (C.card : F)+1

theorem stem_band (i : Fin 6) : InBand 1 0 (stem i) := by
  refine ⟨⟨one_ne_zero,?_,?_⟩,?_,?_⟩ <;> fin_cases i <;> decide

theorem seed_marks (i : Fin 6) :
    Ordinary (startAt i) ∧ Ordinary (endAt i) ∧ startAt i ≠ endAt i := by
  fin_cases i <;> decide

/-- Both image cardinalities are checked; dropping them would
illegitimately replace a multiset equality by a set equality. -/
theorem seed_weights (i : Fin 6) :
    (weights (stem i) (startAt i)).card = (stem i).card ∧
    (weights (stem i) (endAt i)).card = (stem i).card ∧
    weights (stem i) (startAt i) = weights (stem i) (endAt i) := by
  fin_cases i <;> decide

theorem seed_collision (i : Fin 6) : Collision (stem i) (startAt i) (endAt i) := by
  obtain ⟨hs,ht,hne⟩ := seed_marks i
  obtain ⟨h₁,h₂,he⟩ := seed_weights i
  have h : startAt i + endAt i = 1 := by rw [endAt,add_comm,sub_add_cancel]
  exact ⟨stem_band i,hne,(interior_eq _ hs ht).mpr (back_to_drift h h₁ h₂ he)⟩

theorem seed_turn (i : Fin 6) : turn (stem i) ≠ 0 := by
  fin_cases i <;> decide

theorem seed_good (i : Fin 6) :
    GoodSum (stem i) ∧ GoodSum (reflected (stem i)) := by
  fin_cases i <;> decide

theorem seed_reflect_turn (i : Fin 6) : turn (reflected (stem i)) ≠ 0 := by
  rw [reflected_turn,(seed_collision i).base,zero_sub]
  exact neg_ne_zero.mpr (seed_turn i)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
