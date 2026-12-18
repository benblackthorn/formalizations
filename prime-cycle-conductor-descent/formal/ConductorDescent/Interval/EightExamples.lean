module

import ConductorDescent.Interval.Eight
import ConductorDescent.Interval.ExceptionalBounds
public import ConductorDescent.Interval.MixedPair
public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.TernaryClasses

/-!
# The three representatives at a common primitive root

At alphabet order fifteen the mixed pair passes all seven lag tests.
The ternary count comes directly from the two disjoint classes.
-/

public section

namespace ConductorDescent.Examples

open Boundary ConductorDescent.Interval

/-- The standard primitive root gives the printed mixed example, and the
ternary set on the same time group has 384 elements. -/
theorem pairs_at_eight :
    (eightRow (root 15) Eight.left, eightRow (root 15) Eight.right) ∈
      normalizedPairs 15 (CyclicTime 8) \ normalizedPairs 3 (CyclicTime 8) ∧
    (normalizedPairs 3 (CyclicTime 8)).encard = 384 := by
  have h := root_primitive 15 (by decide)
  have hit := order_eight_examples (root 15) h
  exact ⟨(hit.2.1 15 (dvd_refl 15) (by decide)).1,
    Ternary.total (h.pow (by decide) rfl : IsPrimitiveRoot (root 15 ^ 5) 3)⟩

/-- Include a repeated factor of three and the extra prime seven.
The projection of the mixed pair has nine preimages. -/
theorem fibre_at_three_fifteen :
    let Q := (eightRow (root 15) Eight.left, eightRow (root 15) Eight.right)
    let N := normalizedPairs 315 (CyclicTime 8)
    Q ∈ N \ normalizedPairs 3 (CyclicTime 8) ∧
      {R ∈ N | projectAtEight 315 R = projectAtEight 315 Q}.encard = 9 := by
  intro Q N
  have hit : Q ∈ N \ normalizedPairs 3 (CyclicTime 8) :=
    ((order_eight_examples (root 15) (root_primitive 15 (by decide))).2.1
      315 (by decide) (by decide)).1
  obtain ⟨_, Y, _, _, all⟩ := exceptional_lifts
  obtain ⟨_, _, _, _, image, _, nine⟩ := all 315 (by decide) (by decide)
  refine ⟨hit, nine _ ?_⟩
  rw [← image]
  exact Set.mem_image_of_mem _ hit

end ConductorDescent.Examples
