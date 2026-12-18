module

import ConductorDescent.Applications.DigitOuter
public import ConductorDescent.Applications.DigitSplice

/-!
# Stacking banks of equal width

The second bank is shifted left by the width of the first.
All copies are built by doubling, without dividing a packed
integer by a long geometric series.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

/-- Repeat one binary column for all assignments to d signs. -/
@[expose]
def copies (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | d + 1 =>
    let v := copies w x d
    spliceBits (w * 2 ^ d) v v

/-- Repeat one coefficient across the assignments. -/
@[expose]
def across (w d : ℕ) (x : Lanes) : Lanes :=
  ⟨copies w x.nz d, copies w x.two d, copies w x.neg d⟩

variable {w p d j : ℕ} {x y : Lanes}

theorem at_left (hp : p < w) : (splice w x y).atBit p = x.atBit p := by
  simp only [splice, Lanes.atBit, splice_low hp]

theorem at_right (w p : ℕ) : (splice w x y).atBit (w + p) = y.atBit p := by
  simp only [splice, Lanes.atBit, splice_high]

theorem copy_bit (hp : p < w) (hj : j < 2 ^ d) (a : ℕ) :
    (copies w a d).testBit (j * w + p) = a.testBit p := by
  induction d generalizing j with
  | zero =>
    rw [show j = 0 by simpa using hj, copies, zero_mul, zero_add]
  | succ d ih =>
    rw [copies]
    by_cases h : j < 2 ^ d
    · rw [splice_low (field_bound hp h), ih h]
    rw [pow_succ] at hj
    have hu : j - 2 ^ d < 2 ^ d := by omega
    have he : j * w + p = w * 2 ^ d + ((j - 2 ^ d) * w + p) := by
      rw [← Nat.add_assoc, Nat.mul_comm w, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    rw [he, splice_high, ih hu]

theorem at_across (hp : p < w) (hj : j < 2 ^ d) :
    (across w d x).atBit (j * w + p) = x.atBit p := by
  simp only [across, Lanes.atBit, copy_bit hp hj]

end ConductorDescent.SharedSigns
