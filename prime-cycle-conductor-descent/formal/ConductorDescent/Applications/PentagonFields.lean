module

public import ConductorDescent.Applications.PentagonBits

/-!
# Fixed-width fields of a row code

Put the first field in the least significant places. A slice
of the columns reads precisely the corresponding field of
each row code.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Read n places starting at position a in a natural number. -/
@[expose]
def piece (x a n : ℕ) := (x >>> a) % 2^n

/-- Read a field from each row. -/
@[expose]
def slice (x : Bits) (a : ℕ) : Bits := fun j => x (a+j)

/-- Place y above the n low places of x. -/
@[expose]
def combine (n : ℕ) (x y : Bits) : Bits := fun j => if j < n then x j else y (j-n)

/-- Concatenate the first n fields, each w places wide. -/
@[expose]
def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack w f n + 2^(n*w) * f n

/-- Columns of a sequence of fields of the same width. -/
@[expose]
def fields (w : ℕ) (f : ℕ → Bits) : Bits := fun j => small f (j/w) (j%w)

variable {n m a w i j : ℕ}

theorem read_slice (x : Bits) (h : a+n ≤ m) :
    value (slice x a) n i = piece (value x m i) a n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [piece, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < n
  · rw [decide_eq_true hj, Bool.true_and, read_bit _ _ hj,
      read_bit _ _ (by omega : a+j < m), slice]
  rw [decide_eq_false hj, Bool.false_and,
    Nat.testBit_lt_two_pow ((read_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_gt hj)))]

theorem read_join (x : Bits) (n m i : ℕ) :
    value x (n+m) i = value x n i + 2^n * value (slice x n) m i := by
  rw [value, rank_split]
  rfl

theorem read_combine (x y : Bits) (n m i : ℕ) :
    value (combine n x y) (n+m) i = value x n i + 2^n * value y m i := by
  have hl : value (combine n x y) n i = value x n i :=
    rank_congr fun j hj => by rw [combine, ite_eq_left hj]
  have hh : slice (combine n x y) n = y := by
    funext j
    rw [slice, combine, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [read_join, hl, hh]

theorem read_cell (hw : 0 < w) (f : ℕ → Bits) (n i : ℕ) :
    value (slice (fields w f) (n*w)) w i = value (f n) w i := by
  apply rank_congr
  intro j hj
  rw [slice, fields, small_eq, Nat.mul_comm n w, Nat.mul_add_div hw,
    Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem read_fields (hw : 0 < w) (f : ℕ → Bits) (n i : ℕ) :
    value (fields w f) (n*w) i = pack w (fun j => value (f j) w i) n := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [Nat.succ_mul, read_join, ih, read_cell hw, pack]

end ConductorDescent.Pentagon.Binary
