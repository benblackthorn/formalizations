module

public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.Data.Set.Card

/-!
# Five cycles and the half-turn at length twenty-four

The cycle criterion applies to arbitrary complex entries of modulus one.
The count is for normalized ordered pairs before passing to classes.
-/

public section

namespace ConductorDescent

/-- At length twenty-four, splitting both completed rows and all corrected lists
into cycles of length five forces every entry to be a fifth root. -/
@[expose]
def PentagonDescent : Prop :=
  ∀ A B : CyclicTime 24 → ℂ, (∀ x, ‖A x‖ = 1) → (∀ x, ‖B x‖ = 1) →
    SplitsIntoCycles 5 5 (completedRow A) → SplitsIntoCycles 5 5 (completedRow B) →
    (∀ t : CyclicTime 24, t ≠ 1 → SplitsIntoCycles 10 5 (correctedList A B t)) →
    IsRow 5 A ∧ IsRow 5 B

/-- At length twenty-four the normalized set is constant through all positive
powers of five. Its 405,504 pairs form 34 classes. A half-turn conjugates both rows. -/
@[expose]
def PairsAtTwentyFour : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    normalizedPairs (5 ^ a) (CyclicTime 24) = normalizedPairs 5 (CyclicTime 24) ∧
    (normalizedPairs (5 ^ a) (CyclicTime 24)).encard = 405504 ∧
    (cyclicClasses (5 ^ a) 24).encard = 34 ∧
    ∀ A B : CyclicTime 24 → ℂ, (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 24) →
      ∀ j : CyclicTime 24, A (j * Multiplicative.ofAdd 12) = star (A j) ∧
        B (j * Multiplicative.ofAdd 12) = star (B j)

end ConductorDescent
