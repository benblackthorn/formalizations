module

public import ConductorDescent.Statements.Descent
public import ConductorDescent.Interval.Finish
public import ConductorDescent.Statements.SmallPrimes
import ConductorDescent.Interval.SevenSites.Odd

/-!
# Descent, ordered-pair counts and the smaller odd primes
-/

public section

namespace ConductorDescent

universe u

/-- For `p = 3, 5, 7` at order `4p − 1`, preserving pooled lags forces zero cycle heights. -/
theorem small_odd_rephasing :
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → 3 ≤ p → p < 11 → Fintype.card G = 4 * p - 1 →
    ∀ P ∈ normalizedPairs p G, ∀ (U : SiteHeights G) (a b : Fin 3 → ℤ),
      CycleHeights p P.1 U.1 a → CycleHeights p P.2 U.2 b →
      PreservesPooledLags P U → U = 0 ∧ a = 0 ∧ b = 0 := by
  intro p G _ _ hp lo hi size P pair U a b A B pres
  exact Interval.SevenSites.small_odd hp lo hi size pair A B pres

theorem interval_descent_statement : IntervalDescent.{u} := interval_descent

theorem existence_and_counts_statement : ExistenceAndCounts.{u} := existence_and_counts

theorem small_odd_rephasing_statement : SmallOddRephasing.{u} := small_odd_rephasing

end ConductorDescent
