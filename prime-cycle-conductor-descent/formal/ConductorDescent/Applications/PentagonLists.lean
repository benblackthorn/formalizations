module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.SplitPairs

/-!
# From powers of five to pentagons

Normalization makes each completed row sum to zero. The corrected list at every
nonzero lag has sum zero by the pair equation. The prime-power argument applies
to all these lists, including the two separate corrections at a given lag.
-/

public section

namespace ConductorDescent

/-- Every normalized pair of length 24 over a nontrivial power of five
satisfies the unit-modulus and partition hypotheses of the pentagon theorem. -/
theorem pentagons_of_pair {a : ℕ} (ha : 1 ≤ a) {A B : CyclicTime 24 → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 24)) :
    (∀ x, ‖A x‖ = 1) ∧ (∀ x, ‖B x‖ = 1) ∧
    SplitsIntoCycles 5 5 (completedRow A) ∧ SplitsIntoCycles 5 5 (completedRow B) ∧
    ∀ t : CyclicTime 24, t ≠ 1 → SplitsIntoCycles 10 5 (correctedList A B t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ha
  exact split_of_normalized (r := 5) (by simp [CyclicTime]) h

end ConductorDescent
