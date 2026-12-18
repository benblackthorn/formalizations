module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.UnequalRows

/-!
# Reading one field in each group

The low nineteen fields and the next n fields record the
selected sites in reverse order. The last bit is read from
the known term.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck


variable {w n j p k : ℕ} {s x : ℕ → ℕ}

private theorem pack_bit (hp : p < w) (hj : j < n) (hc : j < Solo.count (maskColumn s p) k) :
    (packSites w n s x k).testBit (j * w + p) =
      (x (Solo.pos (maskColumn s p) (Solo.count (maskColumn s p) k - 1 - j) k)).testBit p := by
  induction k generalizing j with
  | zero => simp [Solo.count] at hc
  | succ k ih =>
    rw [packSites, choose_bit, repeat_bit hp hj, Solo.pos, Solo.count]
    rw [Solo.count] at hc
    cases hh : maskColumn s p k
    · simp only [hh, Bool.toNat_false, Nat.add_zero] at hc
      rw [show (s k).testBit p = false from hh]
      simpa only [hh, Bool.false_and, Bool.false_eq_true, ite_false, Bool.toNat_false,
        Nat.add_zero] using ih hj hc
    rw [show (s k).testBit p = true from hh, ite_eq_left rfl,
      Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
    simp only [hh, Bool.toNat_true, Nat.add_sub_cancel, Bool.true_and, beq_iff_eq] at hc ⊢
    cases j with
    | zero =>
      simp [hp.not_ge, mask_bit hp]
    | succ j =>
      have hn : Solo.count (maskColumn s p) k ≠ Solo.count (maskColumn s p) k - (j + 1) := by omega
      have hl : w ≤ (j + 1) * w + p := by rw [Nat.succ_mul]; omega
      have he : (j + 1) * w + p - w = j * w + p := by rw [Nat.succ_mul]; omega
      simp only [hl, decide_true, Bool.true_and, he, DigitCheck.mask,
        Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hl, decide_false, Bool.and_false,
        Bool.or_false, ite_eq_right hn]
      rw [show Solo.count (maskColumn s p) k - (j + 1) =
        Solo.count (maskColumn s p) k - 1 - j by omega]
      exact ih (by omega) (by omega)

variable {f g y : ℕ → ℕ} {b : ℕ}

theorem low_field (hp : p < w) (hj : j < 19) (hf : Solo.count (maskColumn f p) 29 = 19) :
    (concatenate w n f g x y b).testBit (j * w + p) =
      (x (Solo.pos (maskColumn f p) (19 - 1 - j) 29)).testBit p := by
  have hl := field_bound hp hj
  have hu := field_bound hp (show j < 19 + n by omega)
  have he := pack_bit (x := x) hp hj (show j < Solo.count (maskColumn f p) 29 by omega)
  rw [hf] at he
  simp only [concatenate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    hl.not_ge, hu.not_ge, decide_false, Bool.false_and, Bool.or_false, DigitCheck.mask,
    Nat.testBit_two_pow_sub_one, hl, decide_true, Bool.and_true, he]

theorem mid_field (hp : p < w) (hj : j < n) (hg : Solo.count (maskColumn g p) 29 = n) :
    (concatenate w n f g x y b).testBit ((19 + j) * w + p) =
      (y (Solo.pos (maskColumn g p) (n - 1 - j) 29)).testBit p := by
  have hl : w * 19 ≤ (19 + j) * w + p := by rw [Nat.add_mul, Nat.mul_comm 19]; omega
  have hx : (19 + j) * w + p - w * 19 = j * w + p := by
    rw [Nat.add_mul, Nat.mul_comm 19]; omega
  have hu := field_bound hp (show 19 + j < 19 + n by omega)
  have he := pack_bit (x := y) hp hj (show j < Solo.count (maskColumn g p) 29 by omega)
  rw [hg] at he
  simp only [concatenate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, hx,
    hl, hu.not_ge, decide_false, Bool.false_and, Bool.or_false, DigitCheck.mask,
    Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hl, decide_true, Bool.and_true, he,
    field_bound hp hj, Bool.true_and, Bool.and_false, Bool.false_or]

theorem end_field (w n p : ℕ) (f g x y : ℕ → ℕ) (b : ℕ) :
    (concatenate w n f g x y b).testBit ((19 + n) * w + p) = b.testBit p := by
  have hl : w * 19 ≤ (19 + n) * w + p := by rw [Nat.add_mul, Nat.mul_comm 19]; omega
  have hx : (19 + n) * w + p - w * 19 = w * n + p := by
    rw [Nat.add_mul, Nat.mul_comm 19, Nat.mul_comm n]; omega
  have hu : w * (19 + n) ≤ (19 + n) * w + p := by rw [Nat.mul_comm w]; omega
  have hz : (19 + n) * w + p - w * (19 + n) = p := by rw [Nat.mul_comm w]; omega
  simp only [concatenate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    hl, hu, hx, hz, DigitCheck.mask, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hl,
    Nat.not_lt.mpr (Nat.le_add_right (w * n) p), decide_false, decide_true,
    Bool.true_and, Bool.and_false, Bool.false_or]

end ConductorDescent.Unequal
