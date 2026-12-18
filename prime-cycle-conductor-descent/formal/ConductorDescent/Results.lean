module

public import ConductorDescent.Statements.Boundary
public import ConductorDescent.OrderFive.Pair
import ConductorDescent.Boundary.Counting
import ConductorDescent.Boundary.Energy

/-!
# Independent phases, boundary descent and the pair of order five

Each theorem is also given in the form of its named proposition. The boundary theorem
alone uses the odd-order theorem, through the hypothesis on the given group.
-/

public section

namespace ConductorDescent

open Boundary

universe u

/-- In the definition of Legendre pairs, independent row phases preserve every lag. -/
theorem phase_invariance :
  ∀ (k : ℕ), 0 < k → ∀ (G : Type u) [Group G] [Fintype G], 1 < Fintype.card G →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B → ∀ a ∈ roots k, ∀ b ∈ roots k,
      ∀ t : G, autocorrelation (phase a A) t = autocorrelation A t ∧
        autocorrelation (phase b B) t = autocorrelation B t := by
  intro k hk G _ _ _ A B _ _ a ha b hb t
  exact ⟨autocorrelation_phase hk.ne' a ha A t, autocorrelation_phase hk.ne' b hb B t⟩

/-- The boundary theorem for an odd alphabet of least prime divisor `p`, conditional
on the odd-order theorem for `G`. The conductors refer to the original rows. -/
theorem boundary_descent :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → Fintype.card G = 2 * p - 1 → FeitThompson G →
      (∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
        HasBoundaryNormalization k p A ∧ HasBoundaryNormalization k p B ∧
        rowConductor A = p ∧ rowConductor B = p) ∧
      normalizedPairs k G = normalizedPairs p G ∧
      (legendrePairs k G).ncard = (k / p) ^ 2 * (legendrePairs p G).ncard := by
  intro k p G _ _ hk ko least n ft
  have eq := normalized_eq hk ko least n ft
  exact ⟨row_conclusions hk ko least n eq, eq, ordered_count hk ko least n eq⟩

/-- Independent phases in the notation of the statement module. -/
theorem phase_invariance_statement : PhaseInvariance.{u} := phase_invariance

/-- Boundary descent in the notation of the statement module. -/
theorem boundary_descent_statement : BoundaryDescent.{u} := boundary_descent

/-- The example in the notation of the statement module. -/
theorem order_five_example_statement : OrderFiveExample := order_five_example

end ConductorDescent
