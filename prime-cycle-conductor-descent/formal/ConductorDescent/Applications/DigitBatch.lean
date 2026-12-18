module

public import ConductorDescent.Applications.DigitSystems
public import ConductorDescent.Applications.DigitScore

/-!
# Several digit systems at once

Bit positions within each packed field may refer to different
mask indices, signs and orientation choices. Keep the row and
choice functions explicit for the later batches.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- An assignment of one digit system to each position below the width. -/
structure Batch where
  /-- Number of systems in the batch. -/
  width : ℕ
  /-- Roster index at a given position. -/
  row : ℕ → ℕ
  /-- The three bits of sign and orientations at a given position. -/
  code : ℕ → ℕ

/-- The bit set of positions where a property holds. -/
@[expose]
def bits (w : ℕ) (f : ℕ → Bool) : ℕ :=
  Plane.anyBit (fun i => if f i then 1 <<< i else 0) w

/-- The indicated time coordinate. -/
@[expose]
def time (j : ℕ) : CyclicTime 29 := Multiplicative.ofAdd j

/-- Concatenate the two physical words. -/
@[expose]
def join (u v : ResidueWord) : Word :=
  fun i => if i < 29 then u (time i) else v (time (i - 29))

/-- The two height words in a system. -/
@[expose]
def height (n c : ℕ) (b : Bool) : Heights :=
  if b then signed (rightMask n) (relative c) else signed (leftMask n) 1

/-- True for the row with negative displacement on the marked set. -/
@[expose]
def negative (B : Batch) (b : Bool) : ℕ :=
  if b then bits B.width (fun p => (B.code p).testBit 2) else 0

/-- Time reversal on the given projection. -/
@[expose]
def reversed (B : Batch) (a : Bool) : ℕ :=
  bits B.width (fun p => direction (B.code p) a)

/-- Positions whose chosen pivot is j. -/
@[expose]
def fixed (B : Batch) (j : ℕ) : ℕ :=
  bits B.width (fun p => decide (j = anchor (B.row p)))

/-- Mask membership by row and column. -/
@[expose]
def moving (B : Batch) (b : Bool) (j : ℕ) : ℕ :=
  OddCatalog.small (fun i => bits B.width (fun p =>
    if b then yBit (B.row p) i else xBit (B.row p) i)) j

/-- The source of an edge with displacement one. -/
@[expose]
def source (B : Batch) (b : Bool) (t i : ℕ) : ℕ :=
  let x := moving B b i
  (x ^^^ moving B b ((i + t) % 29)) &&& (x ^^^ negative B b)

variable {B : Batch} {w p j : ℕ}

theorem bits_at (hp : p < w) (f : ℕ → Bool) : (bits w f).testBit p = f p := by
  rw [Bool.eq_iff_iff, bits, Plane.anyBit_iff]
  simp only [Nat.shiftLeft_eq, one_mul]
  constructor
  · rintro ⟨i, _, h⟩
    split at h
    · rw [Nat.testBit_two_pow, decide_eq_true_iff] at h
      subst i
      assumption
    simp at h
  intro h
  exact ⟨p, hp, by simp [h]⟩

theorem height_at (hp : p < B.width) (hj : j < 29) (b : Bool) :
    height (B.row p) (B.code p) b (time j) =
      if (moving B b j).testBit p then
        if (negative B b).testBit p then -1 else 1 else 0 := by
  cases b <;> simp [height, moving, time, signed, relative, leftMask, rightMask,
    OddCatalog.small_eq, negative, bits_at hp, ZMod.val_natCast_of_lt hj]

end ConductorDescent.DigitCheck
