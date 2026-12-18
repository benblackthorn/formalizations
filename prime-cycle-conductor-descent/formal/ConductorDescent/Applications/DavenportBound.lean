module

import Mathlib.Tactic.Ring

/-!
# The strict energy comparisons in the sumset induction

For a ≤ b the product (a+b−1)(b−a+1) is strictly below b² if a ≥ 2.
At equal sizes at least three a second strict comparison applies.
-/

public section

namespace ConductorDescent.Davenport

private theorem strict_sum (a b : ℕ) (ha : 2 ≤ a) (hb : a ≤ b) :
    (a + b - 1) * (a * b + (a ^ 2 - a) * (b - a)) < a ^ 2 * b ^ 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hi : 2 + a + (2 + a + d) - 1 = 3 + a + a + d := by omega
  rw [hi, Nat.add_sub_cancel_left, show (2 + a) ^ 2 - (2 + a) = (2 + a) * (1 + a) by
    have : (2 + a) ^ 2 = (2 + a) * (1 + a) + (2 + a) := by ring
    omega]
  apply Nat.lt_of_add_one_le
  rw [show (2 + a) ^ 2 * (2 + a + d) ^ 2 =
      (3 + a + a + d) * ((2 + a) * (2 + a + d) + (2 + a) * (1 + a) * d) +
        (2 + a) ^ 2 * (1 + a) ^ 2 by ring]
  exact Nat.add_le_add_left (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) _

private theorem strict_square (a : ℕ) (ha : 3 ≤ a) :
    (a + a - 1) * (a * a + (a ^ 2 - a) * 1) < a ^ 2 * a ^ 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 3 + a + (3 + a) - 1 = 5 + 2 * a by omega, mul_one,
    show (3 + a) ^ 2 - (3 + a) = (3 + a) * (2 + a) by
      have : (3 + a) ^ 2 = (3 + a) * (2 + a) + (3 + a) := by ring
      omega]
  rw [show (3 + a) ^ 2 * (3 + a) ^ 2 =
      (5 + 2 * a) * ((3 + a) * (3 + a) + (3 + a) * (2 + a)) +
        (3 + a) * (a ^ 3 + 5 * a ^ 2 + 7 * a + 2) by ring]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))

theorem full_bound {a b d : ℕ} (ha : 3 ≤ a) (hb : a ≤ b)
    (h : a ^ 2 * b ^ 2 ≤ (a + b - 1) * (a * b + (a ^ 2 - a) * d)) :
    b - a < d ∧ 2 ≤ d := by
  have hl : b - a < d := by
    by_contra! hn
    exact (strict_sum a b (by omega) hb).not_ge (h.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)))
  refine ⟨hl, ?_⟩
  by_cases he : a = b
  · subst b
    by_contra! hn
    exact (strict_square a ha).not_ge (h.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)))
  omega

end ConductorDescent.Davenport
