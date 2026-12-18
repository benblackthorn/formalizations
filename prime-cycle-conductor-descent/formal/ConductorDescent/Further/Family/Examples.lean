module

public import ConductorDescent.Further.Family.Final
public import ConductorDescent.OrderFive.Pair
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.PrimeCounts
import Mathlib.Tactic.NormNum.Prime

/-!
# Two slots over the fifteenth roots

The length-five example uses two completed cycles of length three.
Both prime thresholds are one. Apply the two conclusions with the
same concrete pair.
-/

public section

namespace ConductorDescent.Examples

open Boundary ConductorDescent.Interval

/-- The original and projected points both lie in families with ternary starts. -/
theorem two_slots_at_five :
    let ω := root 15 ^ 5
    let A := fiveRow ω ![0, 1, 2, 2, 1]
    let B := fiveRow ω ![0, 2, 1, 1, 2]
    let π := primaryProjection 15 3
    (∃ R ∈ normalizedPairs 3 (Multiplicative (ZMod 5)), InUnitFamily R (A, B)) ∧
    (∃ R ∈ normalizedPairs 3 (Multiplicative (ZMod 5)), InUnitFamily R (π ∘ A, π ∘ B)) := by
  intro ω A B π
  have pair : (A, B) ∈ normalizedPairs 3 (Multiplicative (ZMod 5)) :=
    (order_five_example (root 15) (root_primitive 15 (by decide))).1
  have size : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have count : Fintype.card (Multiplicative (ZMod 5)) + 1 = 2 * 3 := by rw [size]
  have cycles {W : Multiplicative (ZMod 5) → ℂ} (row : IsRow 3 W) (sum : rowSum W = -1) :
      SplitsIntoCycles 2 3 (completedRow W) := by
    obtain ⟨a, z⟩ := completed_zero row sum
    exact prime_cycles Nat.prime_three a z (Fintype.card_option.trans count)
  have at15 := Further.Family.alphabet (by decide : 3 ∣ 15) pair
  have hit := primary_family_bound 15 3 3 2 _ (by decide) (by decide) (by norm_num)
    Nat.prime_three (by decide) (by decide) (by omega) count (A, B) at15
    (cycles pair.1.1 pair.2.1) (cycles pair.1.2.1 pair.2.2)
    (prime_lag_cycles Nat.prime_three count pair.1)
  obtain ⟨R, _, hr, member⟩ := hit.1
  exact ⟨hit.2.2 (by decide), R, hr, member⟩

end ConductorDescent.Examples
