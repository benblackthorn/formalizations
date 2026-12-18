module

public import ConductorDescent.Interval.CubicPack

/-!
# Repeated blocks of bits

A block with no bits above its width can be repeated
by shifts and unions. Reading at a multiple of the
width plus an offset recovers the original offset bit.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

/-- The given bit bound is exclusive. -/
@[expose]
def Fits (w x : ℕ) : Prop := ∀ i, w ≤ i → x.testBit i = false

/-- Repeat a block with step w. -/
@[expose]
def tile (w x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => x ||| (tile w x n <<< w)

variable {w x : ℕ}

theorem Fits.repeat (h : Fits w x) (n : ℕ) : Fits (n*w) (tile w x n) := by
  induction n with
  | zero => intro i _; simp [tile]
  | succ n ih =>
    intro i hi
    rw [Nat.succ_mul] at hi
    rw [tile,Nat.testBit_or,h i (by omega),Nat.testBit_shiftLeft,ih _ (by omega)]
    simp

theorem Fits.bit (h : Fits w x) (n q r : ℕ) (a : q < n) (b : r < w) :
    (tile w x n).testBit (q*w+r) = x.testBit r := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases q with
    | zero => simp [Nat.not_le.mpr b]
    | succ q =>
      rw [Nat.succ_mul,h _ (by omega),decide_eq_true (by omega),
        show q*w+w+r-w = q*w+r by omega,ih q (by omega)]
      simp

/-- A block of w consecutive set bits at index j. -/
@[expose]
def bar (w j : ℕ) := (2^w-1) <<< (j*w)

theorem bar_bit (w j i : ℕ) :
    (bar w j).testBit i = (decide (j*w ≤ i) && decide (i-j*w < w)) := by
  rw [bar,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem bar_at (w j q r : ℕ) (b : r < w) :
    (bar w j).testBit (q*w+r) = decide (j = q) := by
  rw [bar_bit]
  rcases lt_trichotomy j q with lt | eq | gt
  · have m := Nat.mul_le_mul_right w lt
    rw [Nat.succ_mul] at m
    simp [lt.ne,show ¬q*w+r-j*w < w by omega]
  · subst q
    simp [b]
  have m := Nat.mul_le_mul_right w gt
  rw [Nat.succ_mul] at m
  simp [gt.ne',show ¬j*w ≤ q*w+r by omega]

theorem bar_fits (w j n : ℕ) (h : j < n) : Fits (n*w) (bar w j) := by
  intro i hi
  have m := Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at m
  simp [bar_bit,show ¬i-j*w < w by omega]

end ConductorDescent.Interval.Cubic
