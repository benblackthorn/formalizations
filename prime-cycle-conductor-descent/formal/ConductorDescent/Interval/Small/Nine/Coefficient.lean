module

public import ConductorDescent.Interval.Small.Nine.Window
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Contribution to a selected coefficient
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

theorem shift_eq (d k : ℕ) : d <<< (58 * k) = d * radix ^ k := by
  rw [Nat.shiftLeft_eq, pow_mul, radix]

theorem Window.select {i j d : ℕ} (hj : j ≤ 80) (hd : d < 2 ^ 31) :
    Window ((d * radix ^ i) * radix ^ (80 - j)) (if i = j then d else 0) (2^31) := by
  rw [Nat.mul_assoc, ← pow_add]
  rcases lt_trichotomy i j with lo | rfl | hi
  · rw [ite_eq_right lo.ne]
    refine ⟨Nat.zero_le _, d * radix ^ (i + (80-j)), 0, ?_, by simp⟩
    exact Nat.mul_le_mul hd.le (Nat.pow_le_pow_right (by decide : 0 < radix)
      (show i + (80-j) ≤ 79 by omega))
  · rw [ite_eq_left rfl, Nat.add_sub_of_le hj]
    exact ⟨hd.le, 0, 0, Nat.zero_le _, by simp⟩
  rw [ite_eq_right hi.ne']
  let n := i - j - 1
  have eq : i + (80-j) = n + 1 + 80 := by unfold n; omega
  refine ⟨Nat.zero_le _, 0, d * radix ^ n, Nat.zero_le _, ?_⟩
  rw [eq, pow_add, pow_succ, zero_add, zero_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

end ConductorDescent.Interval.Small.NineSites
