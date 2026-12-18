module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.NativeKeys

/-!
# Simultaneous arithmetic in binary columns

A word has one column for each binary digit, with the least
significant digit first. This file gives the elementary reads
for masking, translating and extending such words.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys

export Packed (Bits)

/-- A constant in every row. -/
@[expose]
def fill (x : ℕ) : Bits := fun j => if x.testBit j then space else 0

/-- Keep only the low n places. -/
@[expose]
def low (n : ℕ) (x : Bits) : Bits := fun j => if j < n then x j else 0

/-- Prepend n zero places. -/
@[expose]
def shift (n : ℕ) (x : Bits) : Bits := fun j => if j < n then 0 else x (j-n)

/-- Keep the chosen rows and give all other rows value zero. -/
@[expose]
def mask (m : ℕ) (x : Bits) : Bits := fun j => m &&& x j

/-- The result in a row of passing one condition through a constant. -/
@[expose]
def digit (b : Bool) : ℕ := if b then 1 else 0

variable {i n m : ℕ}

theorem read_next (x : Bits) (n i : ℕ) :
    value x (n+1) i = value x n i + 2^n * digit ((x n).testBit i) := by
  rw [value, rank, value, digit]
  split <;> simp

theorem read_lt (x : Bits) (n i : ℕ) : value x n i < 2^n :=
  rank_bound _ _

theorem read_shorten (x : Bits) (h : value x (n+1) i < 2^n) :
    value x n i = value x (n+1) i := by
  rw [read_next, digit] at h ⊢
  split <;> simp_all
  omega

theorem read_zero (n i : ℕ) : value (fun _ => 0) n i = 0 := by
  induction n with
  | zero => rfl
  | succ j ih => simp [read_next, ih, digit]

theorem read_low (x : Bits) (h : n ≤ m) : value (low n x) m i = value x n i := by
  induction m, h using Nat.le_induction with
  | base => exact rank_congr fun j hj => by rw [low, ite_eq_left hj]
  | succ j hj ih => rw [read_next, ih]; simp [low, Nat.not_lt.mpr hj, digit]

theorem read_shift (x : Bits) (n m i : ℕ) :
    value (shift n x) (n+m) i = 2^n * value x m i := by
  have hz : value (shift n x) n i = 0 := by
    rw [← read_zero n i]
    exact rank_congr fun j hj => by rw [shift, ite_eq_left hj]
  have hh (j : ℕ) : shift n x (n+j) = x j := by
    rw [shift, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [value, rank_split]
  unfold value at hz
  simp only [hh, hz, zero_add]
  rfl

theorem read_mask (m : ℕ) (x : Bits) (n i : ℕ) :
    value (mask m x) n i = if m.testBit i then value x n i else 0 := by
  split
  · next h => exact rank_congr fun j _ => by rw [mask, Nat.testBit_and, h, Bool.true_and]
  next h =>
    rw [← read_zero n i]
    exact rank_congr fun j _ => by simp [mask, h]

theorem read_bit (x : Bits) (i : ℕ) {j n : ℕ} (h : j < n) :
    (value x n i).testBit j = (x j).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [read_next, digit]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | rfl
    · cases hx : (x n).testBit i
      · simpa using ih hj
      simp only [ite_true, mul_one, Nat.add_comm (value x n i), Nat.testBit_two_pow_add_gt hj,
        ih hj]
    cases hx : (x j).testBit i
    · simp [Nat.testBit_lt_two_pow (read_lt _ _ _)]
    rw [ite_eq_left rfl, mul_one, Nat.add_comm, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (read_lt _ _ _)]
    rfl

theorem read_fill (hi : i < width) {x : ℕ} (hx : x < 2^n) : value (fill x) n i = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · rw [read_bit _ _ hj]
    cases hb : x.testBit j <;> simp [fill, hb, space_bit hi]
  have he : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)
  rw [Nat.testBit_lt_two_pow ((read_lt _ _ _).trans_le he), Nat.testBit_lt_two_pow (hx.trans_le he)]

end ConductorDescent.Pentagon.Binary
