module

public import ConductorDescent.Examples
public import ConductorDescent.ShortSums.Descent
public import ConductorDescent.ShortSums.Rows
import Mathlib.Tactic.NormNum.Prime

/-!
# Two nonzero sums at length five

The same two actual rows witness the energy and sign hypotheses, the
cycle partitions and the descent argument. Solvability here follows
from commutativity.
-/

public section

namespace ConductorDescent.Examples

private theorem five_size : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
  rw [Fintype.card_multiplicative, ZMod.card]

/-- These independently phased sums have total energy two. -/
theorem energy_at_five : ‖rowSum first‖ ^ 2 + ‖rowSum second‖ ^ 2 = 2 :=
  (sum_energy 15 (Multiplicative (ZMod 5)) (by decide) (by decide)
    (by rw [five_size]; decide) _ _ order_five_at_root.1).1

/-- The completed rows have two triangles and each corrected list has four. -/
theorem partitions_at_five :
    rowSum first ≠ 0 ∧ rowSum second ≠ 0 ∧
    ∃ a b : ℂ, (phase a first, phase b second) ∈
      normalizedPairs 15 (Multiplicative (ZMod 5)) ∧
      SplitsIntoCycles 2 3 (completedRow (phase a first)) ∧
      SplitsIntoCycles 2 3 (completedRow (phase b second)) ∧
      (∀ t : Multiplicative (ZMod 5), t ≠ 1 →
        SplitsIntoCycles 4 3 (correctedList (phase a first) (phase b second) t)) := by
  obtain ⟨na, nb, a, b, _, _, pair, ca, cb, lags⟩ :=
    boundary_splitting 15 3 (Multiplicative (ZMod 5)) (by decide) (by decide) (by norm_num)
      five_size first second order_five_at_root.1
  exact ⟨na, nb, a, b, pair, ca, cb, lags⟩

/-- Both rows admit a unique signing. -/
theorem signs_at_five : UniqueSign 15 first ∧ UniqueSign 15 second :=
  (signed_sums 15 (Multiplicative (ZMod 5)) (by decide) (by decide) (by rw [five_size]; decide)
    first second order_five_at_root.1 partitions_at_five.1 partitions_at_five.2.1).2.2

/-- Apply the two-cycle lemma to the two rows just obtained. -/
theorem two_cycles_at_five :
    ∃ a b : ℂ, (phase a first, phase b second) ∈
      normalizedPairs 15 (Multiplicative (ZMod 5)) ∧
      IsRow 3 (phase a first) ∧ IsRow 3 (phase b second) := by
  obtain ⟨a, b, pair, ca, cb, lag⟩ := partitions_at_five.2.2
  have ft : FeitThompson (Multiplicative (ZMod 5)) := fun _ => inferInstance
  exact ⟨a, b, pair, two_cycle_descent 15 3 (Multiplicative (ZMod 5)) (by decide) (by decide)
    (by decide) (by decide) five_size ft _ _ pair.1.1 pair.1.2.1 ca cb
    lag⟩

end ConductorDescent.Examples
