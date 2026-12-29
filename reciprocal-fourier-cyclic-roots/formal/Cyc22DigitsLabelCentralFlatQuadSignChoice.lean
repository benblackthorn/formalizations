module

public import Cyc22DigitsLabelCentralFlatQuadTwinSigns
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

/-- Five listed four-residue flag patterns. -/
abbrev flags : Fin 5 → Keys :=
  ![{3,4,6,9},{3,5,6,9},{3,5,8,9},{0,4,5,6},{2,7,8,9}]

/-- Negation of all residues in a flag set. -/
abbrev reverseKeys (N : Keys) := changeKeys 0 (-1) N

/-- Equality to one of the five listed flag patterns. -/
abbrev listed (N : Keys) :=
  N = flags 0 ∨ N = flags 1 ∨ N = flags 2 ∨ N = flags 3 ∨ N = flags 4

/-- Restriction on singular basis matrices to endpoint cuts and listed flags up to negation. -/
abbrev proposed (N : Keys) :=
  volume (basis N) = 0 →
    N = cutSet (-1) 1 ∨ N = cutSet 1 (-1) ∨ listed N ∨ listed (reverseKeys N)

/-- Nine residue representatives outside the two unit endpoints. -/
abbrev freeNine : List F := [0,2,3,4,5,6,7,8,9]

theorem listed_at {N : Keys} (h : listed N) : ∃ i, N = flags i := by
  rcases h with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  exact ⟨4,h⟩

theorem reverse_twice (N : Keys) : reverseKeys (reverseKeys N) = N := by
  have he : changeKey 0 (-1) ∘ changeKey 0 (-1) = id := by
    funext x
    simp [changeKey]
  rw [reverseKeys,reverseKeys,changeKeys,changeKeys,Finset.image_image,he,Finset.image_id]

theorem free_mem {x : F} (h : x ≠ -1) (k : x ≠ 1) : x ∈ freeNine := by
  have he : ∀ r : F, r ≠ -1 → r ≠ 1 → r ∈ freeNine := by
    intro r
    have hl := ZMod.val_lt r
    rw [← ZMod.natCast_zmod_val r]
    generalize r.val = m at hl ⊢
    interval_cases m <;> decide
  exact he x h k

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
