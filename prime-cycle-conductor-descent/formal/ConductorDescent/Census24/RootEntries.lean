module

public import ConductorDescent.Census24.Opening
public import ConductorDescent.Census24.Places
public import ConductorDescent.Census24.Storage

/-!
# Records for the first comparison

The low sixty bits hold the oriented three-column frame. The
remaining one hundred and twenty hold the correlation residue.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- The three columns, with zero elsewhere. -/
def triple (x y z : ℕ) : Frame :=
  fun j => if j = 0 then x else if j = 1 then y else if j = 2 then z else 0

/-- One transform on three columns. -/
@[expose]
def threeSum (neg : Bool) (x y z : ℕ) : ℕ :=
  Nat.add (Nat.add (place 3 neg 0 x) (place 3 neg 1 y)) (place 3 neg 2 z)

/-- The key of a three-column frame. -/
@[expose]
def threeKey (x y z : ℕ) : ℕ :=
  Nat.mod (Nat.mul (threeSum false x y z) (threeSum true x y z)) (modulus 3)

/-- A row of the initial table. -/
@[expose]
def record (x y : ℕ) : ℕ :=
  let z := content - x - y
  let tag := threeKey x y z
  x + (y + (z + tag * 1048576) * 1048576) * 1048576

/-- Read the key of the recorded row. -/
@[expose]
def readKey (c : ℕ) : ℕ := Nat.shiftRight c 60

variable {w : Word}

theorem three_repr (w : Word) :
    Reads 3 w (triple (column 3 w 0) (column 3 w 1) (column 3 w 2)) := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem threeSum_eq (hw : Balanced w) (neg : Bool) :
    threeSum neg (column 3 w 0) (column 3 w 1) (column 3 w 2) = transform 3 neg w := by
  rw [← (three_repr w).transform_eq hw (by decide) (by decide)]
  simp only [sum_range_succ, range_zero, sum_empty, Nat.zero_add]
  rfl

theorem record_eq {x y z : ℕ} (h : x+y+z = content) :
    record x y = x + (y + (z + threeKey x y z * 1048576) * 1048576) * 1048576 := by
  have he : content - x - y = z := by omega
  simp only [record, he]

theorem record_lt {x y z : ℕ} (h : x+y+z = content) : record x y < 2^180 := by
  have hk : threeKey x y z < modulus 3 :=
    Nat.mod_lt (threeSum false x y z * threeSum true x y z)
      (modulus_pos (by decide : 0 < 3))
  rw [show modulus 3 = 2^120-1 from rfl] at hk
  simp only [Nat.reducePow] at hk
  rw [record_eq h]
  unfold content at h
  simp only [Nat.reducePow]
  omega

theorem read_record {x y z : ℕ} (h : x+y+z = content) :
    readKey (record x y) = threeKey x y z := by
  change record x y >>> 60 = _
  rw [Nat.shiftRight_eq_div_pow, record_eq h]
  unfold content at h
  simp only [Nat.reducePow]
  omega

theorem record_columns (hw : Balanced w) :
    Reads 3 w (fetch 20 (record (column 3 w 0) (column 3 w 1))) := by
  have he := three_columns hw
  intro j hj
  rw [fetch_div, record_eq he]
  unfold content at he
  have l₀ : column 3 w 0 < 1048576 := by omega
  have l₁ : column 3 w 1 < 1048576 := by omega
  have l₂ : column 3 w 2 < 1048576 := by omega
  have div (x y : ℕ) (hx : x < 1048576) : (x+y*1048576) / 1048576 = y := by
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]
  change (_ / 1048576 ^ j) % 1048576 = _
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l₀]
  · rw [pow_one, div _ _ l₀, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l₁]
  rw [pow_two, ← Nat.div_div_eq_div_mul, div _ _ l₀, div _ _ l₁,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l₂]

end ConductorDescent.Census24
