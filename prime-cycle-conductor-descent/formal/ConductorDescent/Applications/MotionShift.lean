module

public import ConductorDescent.Applications.MotionFrame
import Mathlib.Analysis.Complex.Basic

/-!
# Changing the anchor on a motion

A parameter shift by a root in the anchor alphabet preserves that alphabet.
The partitions again exist at the new anchor.
-/

public section

namespace ConductorDescent.Motion

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {q : ℕ} {z : ℂ}

theorem shift_row (ha : IsRow q A) (hz : z ^ q = 1) (U : Heights) : IsRow q (vary A U z) := by
  intro i
  change (A i * z ^ U i) ^ q = 1
  rw [mul_pow, ha i, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    hz, one_zpow]

theorem vary_twice (A : CyclicTime 29 → ℂ) (U : Heights) (z w : ℂ) :
    vary (vary A U z) U w = vary A U (z * w) := by
  funext i
  rw [vary, vary, vary, mul_zpow, mul_assoc]

theorem Family.shift (h : Family A B U V q) (hq : q ≠ 0) (hz : z ^ q = 1) :
    Family (vary A U z) (vary B V z) U V q := by
  refine ⟨shift_row h.first hz _, shift_row h.second hz _, fun w hw => ?_⟩
  rw [vary_twice, vary_twice]
  exact h.circles _ (by rw [norm_mul, hw, mul_one, Complex.norm_eq_one_of_pow_eq_one hz hq])

end ConductorDescent.Motion
