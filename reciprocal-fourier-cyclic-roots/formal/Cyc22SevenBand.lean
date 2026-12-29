module

public import Cyc22SquareKeys

/-!
# Read one actual inserted label in either ordering of the two parity bands
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Lift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- No choice of representative changes the physical coordinates. -/
theorem band_read (V : Shore) (s t : Fin 2) (h : s ≠ t) :
    let A := keys V s
    let B := keys V t
    A.card+B.card = V.card ∧ max A.card B.card = majority V ∧
      (A ∩ B).card = doubles V ∧ (A ∪ B).card + doubles V = V.card := by
  have he : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨key_total V, key_majority V, key_inter V, key_sizes V⟩
  · exact ⟨(add_comm _ _).trans (key_total V), (max_comm _ _).trans (key_majority V),
      (congrArg Finset.card (Finset.inter_comm _ _)).trans (key_inter V), by
        rw [Finset.union_comm]; exact key_sizes V⟩

/-- Orient the two *original* layers, not a changed mask. -/
theorem ordered (V : Shore) :
    ∃ s t : Fin 2, s ≠ t ∧ (keys V s).card = majority V := by
  rcases le_total (keys V 1).card (keys V 0).card with h | h
  · exact ⟨0, 1, by decide, (max_eq_left h).symm.trans (key_majority V)⟩
  · exact ⟨1, 0, by decide, (max_eq_right h).symm.trans (key_majority V)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Lift
end
