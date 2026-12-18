module

public import ConductorDescent.Interval.Counting
public import ConductorDescent.Statements.CyclicPairs
import Mathlib.Tactic.NormNum.Prime

/-!
# Counting at the first possible endpoint

For the cyclic group of order 43 the counting identity applies with prime 11.
It allows both sets to be empty. No successful assignment is asserted.
-/

public section

namespace ConductorDescent.Examples

/-- The assignment count is 22 times the number of distinct circles. -/
theorem count_at_forty_three :
    (successfulAssignments 11 (CyclicTime 43)).Finite ∧
    (circles 11 (CyclicTime 43)).Finite ∧
    (successfulAssignments 11 (CyclicTime 43)).encard =
      22 * (circles 11 (CyclicTime 43)).encard := by
  have h := count_circles 11 (CyclicTime 43) (by norm_num) (by decide)
    (by rw [Fintype.card_multiplicative, ZMod.card])
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end ConductorDescent.Examples
