module

public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The obstruction at length nineteen

The alphabet order can be one. Enlarging the alphabet to order `5 * k` also covers
the case in which the original order has no factor five.
-/

public section

namespace ConductorDescent

/-- The completed rows at lengths 19, 24 and 29 have room for four, five and six
cycles of length five, respectively. This counts occurrences alone. -/
@[expose]
def CompletedRowSizes : Prop :=
  Fintype.card (Option (CyclicTime 19)) = 4 * 5 ∧
  Fintype.card (Option (CyclicTime 24)) = 5 * 5 ∧
  Fintype.card (Option (CyclicTime 29)) = 6 * 5

/-- At length nineteen, an odd alphabet order prime to three admits no Legendre pair. -/
@[expose]
def NoPairAtNineteen : Prop :=
  ∀ k : ℕ, 0 < k → Odd k → ¬ (3 ∣ k) → legendrePairs k (CyclicTime 19) = ∅

/-- In the reduction at length nineteen, the enlarged alphabet has least prime
divisor five and contains all original entries and pairs. -/
@[expose]
def FivefoldReduction : Prop :=
  ∀ k : ℕ, 0 < k → Odd k → ¬ (3 ∣ k) →
    (5 * k).minFac = 5 ∧ roots k ⊆ roots (5 * k) ∧
    legendrePairs k (CyclicTime 19) ⊆ legendrePairs (5 * k) (CyclicTime 19)

end ConductorDescent
