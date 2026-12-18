module

public import ConductorDescent.Applications.PentagonCarry

/-!
# Products of short binary words

Add one shifted copy of the first factor for each set bit
of the second. With the sum of the factor widths all partial
products fit, so the final value is the integer product.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Include the first n places of x and the first k places of y. -/
@[expose]
def times (n : ℕ) (x y : Bits) : ℕ → Bits
  | 0 => fun _ => 0
  | k+1 => add (times n x y k) (mask (y k) (shift k (low n x))) 0

variable {n k m : ℕ}

theorem read_times (x y : Bits) (i : ℕ) (h : n+k ≤ m) :
    value (times n x y k) m i = value x n i * value y k i := by
  induction k with
  | zero => rw [times, read_zero]; simp [value, rank]
  | succ k ih =>
    have hs : value (shift k (low n x)) m i = 2^k * value x n i := by
      have he : m = k+(m-k) := by omega
      rw [he, read_shift, read_low _ (by omega : n ≤ m-k)]
    have ha :
        value (times n x y k) m i + value (mask (y k) (shift k (low n x))) m i =
          value x n i * value y (k+1) i := by
      rw [ih (by omega), read_mask, hs, read_next, Nat.mul_add, digit]
      split
      · rw [mul_one, Nat.mul_comm (2^k)]
      rw [Nat.mul_zero, Nat.mul_zero]
    have hb : value x n i * value y (k+1) i < 2^m := by
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (read_lt _ _ _) (read_lt _ _ _)
    rw [times, add_exact (ha.trans_lt hb), ha]

end ConductorDescent.Pentagon.Binary
