module

public import ConductorDescent.Applications.DigitScore

/-!
# Concatenating packed fields

Keep the prescribed low part of the first word and place
the second above it. This operation is used to attach one
more row to a triangular array.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Concatenate two bit strings at a given cut. -/
@[expose]
def spliceBits (k x z : ℕ) : ℕ := (x &&& mask k) ||| (z <<< k)

/-- Retain the low k bits on each plane and append the other word. -/
@[expose]
def splice (k : ℕ) (x z : Lanes) : Lanes :=
  ⟨spliceBits k x.nz z.nz, spliceBits k x.two z.two, spliceBits k x.neg z.neg⟩

variable {k i w p : ℕ}

theorem splice_low (hi : i < k) (x z : ℕ) :
    (spliceBits k x z).testBit i = x.testBit i := by
  simp only [spliceBits, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    mask_bit hi, decide_eq_false hi.not_ge, Bool.and_true, Bool.false_and, Bool.or_false]

theorem splice_high (i k x z : ℕ) :
    (spliceBits k x z).testBit (k + i) = z.testBit i := by
  simp [spliceBits, mask, Nat.testBit_shiftLeft]

theorem low_coeff (hp : p < w) (hi : i < k) (x z : Lanes) :
    coeff w p i (splice (w * k) x z) = coeff w p i x := by
  have hb := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul, Nat.mul_comm k w] at hb
  have ht : i * w + p < w * k := by omega
  simp only [coeff, Lanes.atBit, splice, splice_low ht]

theorem high_coeff (w p k i : ℕ) (x z : Lanes) :
    coeff w p (k + i) (splice (w * k) x z) = coeff w p i z := by
  simp only [coeff, Lanes.atBit, splice, Nat.add_mul, Nat.add_assoc, Nat.mul_comm k w, splice_high]

theorem score_splice (hp : p < w) (a b : ℕ) (x z : Lanes) (y : Word) :
    score w p (a + b) (splice (w * a) x z) y =
      score w p a x y + score w p b z (fun i => y (a + i)) := by
  rw [score, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [low_coeff hp (Finset.mem_range.mp hi)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * y (a + i)) (high_coeff _ _ _ _ _ _)

end ConductorDescent.DigitCheck
