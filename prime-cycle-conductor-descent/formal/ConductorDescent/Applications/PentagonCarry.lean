module

public import ConductorDescent.Applications.PentagonBits

/-!
# Binary addition and subtraction

Read a carry as the coefficient of the first unused place.
Subtraction uses complemented digits and an initial carry.
Its last carry detects a nonnegative difference.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Incoming carries at a place in the sum. -/
@[expose]
def carry (x y : Bits) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | j+1 => (x j &&& y j) ||| ((x j ^^^ y j) &&& carry x y c j)

/-- Binary addition with a supplied low carry. -/
@[expose]
def add (x y : Bits) (c : ℕ) : Bits :=
  fun j => x j ^^^ y j ^^^ carry x y c j

/-- Complement each digit. -/
@[expose]
def complement (x : Bits) : Bits := fun j => flip (x j)

/-- Subtraction in the rows where the result is nonnegative. -/
@[expose]
def subtract (n : ℕ) (x y : Bits) : Bits :=
  fun j => choose (carry x (complement y) space n) (add x (complement y) space j) (x j)

variable {i n : ℕ} {x y : Bits}

theorem read_add (x y : Bits) (c n i : ℕ) :
    value (add x y c) n i + 2^n * digit ((carry x y c n).testBit i) =
      value x n i + value y n i + digit (c.testBit i) := by
  induction n with
  | zero => simp [value, rank, carry]
  | succ j ih =>
    rw [read_next, read_next x, read_next y, pow_succ, carry, add,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_xor]
    cases h₁ : (x j).testBit i <;> cases h₂ : (y j).testBit i <;>
      cases h₃ : (carry x y c j).testBit i <;> simp [digit, h₃] at ih ⊢ <;> omega

theorem add_exact (h : value x n i + value y n i < 2^n) :
    value (add x y 0) n i = value x n i + value y n i := by
  have he := read_add x y 0 n i
  cases ht : (carry x y 0 n).testBit i <;> simp [ht, digit] at he <;> omega

theorem read_complement (hi : i < width) (x : Bits) (n : ℕ) :
    value x n i + value (complement x) n i + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [read_next, read_next (complement x), complement, flip_bit hi, pow_succ]
    cases h : (x j).testBit i <;> simp [digit] <;> omega

theorem read_subtract (hi : i < width) (x y : Bits) (n : ℕ) :
    value (subtract n x y) n i =
      if value y n i ≤ value x n i then value x n i - value y n i else value x n i := by
  have he := read_add x (complement y) space n i
  have hb := read_complement hi y n
  have hc := read_lt (add x (complement y) space) n i
  cases ht : (carry x (complement y) space n).testBit i
  · simp [space_bit hi, ht, digit] at he
    rw [ite_eq_right (by omega)]
    exact rank_congr fun j _ => by rw [subtract, choose_bit hi, ht]; rfl
  simp [space_bit hi, ht, digit] at he
  rw [ite_eq_left (by omega)]
  have hs : value (subtract n x y) n i = value (add x (complement y) space) n i :=
    rank_congr fun j _ => by rw [subtract, choose_bit hi, ht]; rfl
  omega

end ConductorDescent.Pentagon.Binary
