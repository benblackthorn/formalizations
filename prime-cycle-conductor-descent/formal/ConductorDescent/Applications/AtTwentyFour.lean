module

public import Mathlib.Data.Set.Card
public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.PentagonLists
import ConductorDescent.Applications.PentagonSquare
import ConductorDescent.Applications.PowerStability
import ConductorDescent.Applications.QuarterConclusion
import ConductorDescent.Census24.Five
import ConductorDescent.Census24.OddMultipliers

/-!
# The pentagon criterion and the census on twenty-four sites

Use the sign and order-25 comparisons to finish the bounded
alphabet test. The criterion then reduces every positive power
of five to the census over fifth roots.
-/

public section

namespace ConductorDescent

/-- Splitting into pentagons forces fifth roots even for arbitrary unit entries. -/
theorem pentagon_descent :
  ∀ A B : CyclicTime 24 → ℂ, (∀ x, ‖A x‖ = 1) → (∀ x, ‖B x‖ = 1) →
    SplitsIntoCycles 5 5 (completedRow A) → SplitsIntoCycles 5 5 (completedRow B) →
    (∀ t : CyclicTime 24, t ≠ 1 → SplitsIntoCycles 10 5 (correctedList A B t)) →
    IsRow 5 A ∧ IsRow 5 B := by
  intro A B hn hm ha hb hc
  have square := Pentagon.pure_at_square Census24.signed_criterion Pentagon.Quarter.excluded
  exact pure_of_bounded (Census24.bounded_of_square square) (by decide) (by decide)
    (A := A) (B := B) ⟨hn, hm, ha, hb, hc⟩

/-- The normalized set, its cardinality and classes, and the conjugating half-turn. -/
theorem pairs_at_twenty_four :
  ∀ a : ℕ, 1 ≤ a →
    normalizedPairs (5 ^ a) (CyclicTime 24) = normalizedPairs 5 (CyclicTime 24) ∧
    (normalizedPairs (5 ^ a) (CyclicTime 24)).encard = 405504 ∧
    (cyclicClasses (5 ^ a) 24).encard = 34 ∧
    ∀ A B : CyclicTime 24 → ℂ, (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 24) →
      ∀ j : CyclicTime 24, A (j * Multiplicative.ofAdd 12) = star (A j) ∧
        B (j * Multiplicative.ofAdd 12) = star (B j) := by
  intro a ha
  have same : normalizedPairs (5 ^ a) (CyclicTime 24) = normalizedPairs 5 (CyclicTime 24) := by
    refine Set.Subset.antisymm ?_ (normalized_subset_of_dvd (dvd_pow_self _ (by omega)))
    rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB, he, hf, ht⟩ := pentagons_of_pair ha hp
    obtain ⟨hu, hv⟩ := pentagon_descent A B hA hB he hf ht
    exact ⟨⟨hu, hv, hp.1.2.2⟩, hp.2⟩
  rw [classes_of_stability ha same, same]
  exact ⟨rfl, Census24.five_count, Census24.five_classes, fun _ _ => Census24.five_half⟩

end ConductorDescent
