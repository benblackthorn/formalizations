module

public import ConductorDescent.Statements.Binary
public import ConductorDescent.Statements.Endpoint
public import ConductorDescent.Statements.Heights
public import ConductorDescent.Interval.Parameters
public import ConductorDescent.Interval.BinaryCircle
public import ConductorDescent.Interval.Conductors
public import ConductorDescent.Interval.Counting
public import ConductorDescent.Interval.EndpointFamilies
public import ConductorDescent.Interval.PrimitivePatterns
public import ConductorDescent.Interval.Test
public import ConductorDescent.Interval.SevenSites.Examples
public import ConductorDescent.Statements.SmallPrimes
import ConductorDescent.Interval.SevenSites.Classify

/-!
# The endpoint families and the three binary shapes
-/

public section

namespace ConductorDescent

universe u

/-- At seven, primitive binary motions fixing pooled lags move equally many cycles in each row. -/
theorem binary_shapes :
  ∀ (G : Type u) [Group G] [Fintype G], Fintype.card G = 7 →
    ∀ P ∈ normalizedPairs 2 G, ∀ (U : SiteHeights G) (a b : Fin 3 → ℤ),
      CycleHeights 2 P.1 U.1 a → CycleHeights 2 P.2 U.2 b →
      (∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1) →
      PreservesPooledLags P U →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ MatchesTriple a (movingHeights k) ∧
        MatchesTriple b (movingHeights k) := by
  intro G _ _ size P pair U a b A B prim pres
  exact Interval.SevenSites.classify size pair A B prim pres

theorem primitive_patterns_statement : PrimitivePatterns.{u} := primitive_patterns

theorem circle_test_statement : CircleTest.{u} := circle_test

theorem circle_parameters_statement : CircleParameters.{u} := circle_parameters

theorem circle_conductors_statement : CircleConductors.{u} := circle_conductors

theorem binary_circle_statement : BinaryCircle := binary_circle

theorem endpoint_families_statement : EndpointFamilies.{u} := endpoint_families

theorem count_circles_statement : CountCircles.{u} := count_circles

theorem binary_shapes_statement : BinaryShapes.{u} := binary_shapes

theorem binary_examples_statement : BinaryExamples := binary_examples

end ConductorDescent
