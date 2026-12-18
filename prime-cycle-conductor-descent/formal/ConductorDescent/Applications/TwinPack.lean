module

public import ConductorDescent.Applications.TwinSystem

/-!
# Ten coefficient fields followed by the known term

Pushing one field discards any part above the tenth.
Thus the appended term sees three empty high bits at
each lane.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

variable {w p j : ℕ} {x y : Lanes} {L : ℕ → ℕ} {f : ℕ → Lanes}

private theorem low (hp : p < w) (a b : ℕ) : (beginAt w a b).testBit p = a.testBit p := by
  rw [beginAt, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
  simp [hp.not_ge, mask_bit hp]

private theorem nextField (hp : p < w) (a b j : ℕ) :
    (beginAt w a b).testBit ((j + 1) * w + p) =
      (b.testBit (j * w + p) && decide (j < 9)) := by
  have he : (j + 1) * w + p - w = j * w + p := by rw [Nat.succ_mul]; omega
  have ht : w ≤ (j + 1) * w + p := by rw [Nat.succ_mul]; omega
  have hh : j * w + p < w * 9 ↔ j < 9 := by
    refine ⟨fun h => ?_, field_bound hp⟩
    by_contra! hn
    have hb := Nat.mul_le_mul_right w hn
    rw [Nat.mul_comm 9 w] at hb
    omega
  simp only [beginAt, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, DigitCheck.mask,
    Nat.testBit_two_pow_sub_one, ht, he, hh, Nat.not_lt.mpr ht, decide_false, decide_true,
    Bool.and_false, Bool.true_and, Bool.false_or]

theorem first_bit (hp : p < w) : coeff w p 0 (push w x y) = x.atBit p := by
  simp only [coeff, Nat.zero_mul, Nat.zero_add, push, Lanes.atBit, low hp]

theorem pushed (hp : p < w) (hj : j < 9) :
    coeff w p (j + 1) (push w x y) = coeff w p j y := by
  simp only [coeff, push, Lanes.atBit, nextField hp, hj, decide_true, Bool.and_true]

private theorem clear_high (hp : p < w) (n : ℕ) :
    let x := squeeze w L f n
    let k := 10 * w + p
    x.nz.testBit k = false ∧ x.two.testBit k = false ∧ x.neg.testBit k = false := by
  induction n with
  | zero => simp [squeeze, blank]
  | succ n ih =>
    dsimp only at ih ⊢
    have he (a b) : (beginAt w a b).testBit (10 * w + p) = false := by
      simpa using nextField hp a b 9
    simp only [squeeze, select, choose_bit, push, he, ih.1, ih.2.1, ih.2.2, ite_self, and_self]

theorem original (hp : p < w) (hj : j < 10) :
    coeff w p j (extraField w x y) = coeff w p j x := by
  have ht := field_bound hp hj
  simp only [coeff, extraField, Lanes.atBit, Nat.testBit_or, Nat.testBit_shiftLeft, ht.not_ge,
    decide_false, Bool.false_and, Bool.or_false]

theorem appended (hp : p < w) (n : ℕ) :
    coeff w p 10 (extraField w (squeeze w L f n) y) = y.atBit p := by
  obtain ⟨h₁, h₂, h₃⟩ := clear_high (L := L) (f := f) hp n
  simp only [coeff, extraField, Lanes.atBit, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.mul_comm w 10, h₁, h₂, h₃, Bool.false_or, Nat.le_add_right, Nat.add_sub_cancel_left,
    decide_true, Bool.true_and]

end ConductorDescent.Twin
