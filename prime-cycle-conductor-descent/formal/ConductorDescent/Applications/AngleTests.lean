module

public import ConductorDescent.Applications.DifferenceTests

/-!
# Finite tests on labels of order 125

Use residues up to sign in the interval from 1 to 62, with 1 fixed.
Each set of four labels admits one of two kinds of integer lift. The
same holds for five labels if each is a difference of signed labels
in the set. A nonzero mask records at least one suitable multiplier.
-/

public section

namespace ConductorDescent.AngleTests

open DifferenceTests

/-- Absolute value of the centered residue. -/
@[expose]
def radius (i : ℕ) : ℕ := min (i % 125) (125 - i % 125)

/-- The two ranges of candidate multipliers from 1 through 33. -/
@[expose]
def scale (k : ℕ) : ℕ := k % 33 + 1

/-- Values of absolute size at most 31, or the sparse alternative. -/
@[expose]
def allowed (k i : ℕ) : Bool :=
  if k < 33 then decide (i ≤ 31) else decide (i ≤ 13 ∨ 32 ≤ i ∧ i ≤ 33)

/-- Bit k records that the centered multiple satisfies the kth size test. -/
@[expose]
def candidates (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => candidates i k |||
      if allowed k (radius (scale k * i)) then 2 ^ k else 0

/-- The surviving multipliers for four labels. -/
@[expose]
def four (a b c : ℕ) : ℕ :=
  candidates 1 66 &&& candidates a 66 &&& candidates b 66 &&& candidates c 66

/-- The two bits representing a signed label. -/
@[expose]
def signed (i : ℕ) : ℕ := 2 ^ i ||| 2 ^ (125 - i)

/-- Some two occupied bits differ by i modulo 125. -/
@[expose]
def linked (S i : ℕ) : Bool :=
  S &&& ((S ||| (S <<< 125)) >>> i) != 0

/-- Check a sorted list of five labels. -/
@[expose]
def check (a b c d : ℕ) : Bool :=
  let S := signed 1 ||| signed a ||| signed b ||| signed c ||| signed d
  four a b c &&& candidates d 66 != 0 ||
    !(linked S 1 && linked S a && linked S b && linked S c && linked S d)

/-- Inner loop on the sorted lists. -/
@[expose]
def lists (d : ℕ) : Bool :=
  below (fun c => below (fun b => below (fun a => decide (a ≤ 1) || check a b c d) b) c) d

theorem checked_four :
    below (fun c => below (fun b => below (fun a =>
      decide (a ≤ 1) || four a b c != 0) b) c) 63 = true := by
  decide +kernel

/-- Check the lists with largest entry in one specified interval. -/
@[expose]
def segment (lo hi : ℕ) : Bool :=
  below (fun d => decide (d < lo) || lists d) hi

end ConductorDescent.AngleTests
