module

public import Cyc22DigitsLabelCentralFlatOrbitJoint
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

/-- The physical chart set is identified by four scalar unit
tests together with the already proved cardinality, not by a
nonsquare lookup or a tally. -/
theorem punctured_labels : punctured = ({3,4,5,9} : Keys) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [punctured,Finset.mem_erase,colour_mem]
    rcases hi with rfl|rfl|rfl|rfl <;> decide
  · rw [punctured,Finset.card_erase_of_mem one_square,colour_size]; decide

theorem reflected_labels : reflectedPuncture = ({3,7,8,9} : Keys) := by
  rw [reflectedPuncture,punctured_labels]
  decide

theorem puncture_distinct : punctured ≠ reflectedPuncture := by
  intro e
  have hp : (4 : F) ∈ punctured := by rw [punctured_labels]; decide
  rw [e,reflected_labels] at hp
  exact (by decide : (4 : F) ∉ ({3,7,8,9} : Keys)) hp

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
