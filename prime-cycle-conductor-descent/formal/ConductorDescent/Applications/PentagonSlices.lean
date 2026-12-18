module

public import ConductorDescent.Applications.PentagonReadback

/-!
# Moving among fields of a record

Reading a low field depends only on the indicated prefix.
Skipping a complete prefix gives the same reads as shifting
to its tail.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


variable {x y n a k : ℕ}

theorem low_piece (x : ℕ) (h : a+k ≤ n) :
    piece (piece x 0 n) a k = piece x a k := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [piece, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_add]
  by_cases hj : j < k
  · rw [decide_eq_true (by omega : a+j < n), Bool.true_and]
  rw [decide_eq_false hj, Bool.false_and, Bool.false_and]

theorem early (hx : x < 2^n) (y : ℕ) (h : a+k ≤ n) :
    piece (x + 2^n * y) a k = piece x a k := by
  rw [← low_piece _ h, first_field hx]

theorem later (hx : x < 2^n) (y a k : ℕ) :
    piece (x + 2^n * y) (n+a) k = piece y a k := by
  rw [piece, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (x + 2^n * y) n,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add, piece]

end ConductorDescent.Pentagon.Binary
