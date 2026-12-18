module

public import Mathlib.Data.Nat.Bitwise

/-!
# Packing integers in consecutive fields

Field j starts at bit j · w. Only the low w bits of each
input contribute, even for inputs that exceed the field.
-/

public section

namespace ConductorDescent.DigitCheck

/-- All low w bits. -/
@[expose]
def mask (w : ℕ) : ℕ := 2 ^ w - 1

/-- Pack the low w bits of each input in increasing order. -/
@[expose]
def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((pack w f n) ||| ((f n &&& mask w) <<< (n * w)))

variable {w p : ℕ}

theorem mask_bit (hp : p < w) : (mask w).testBit p = true :=
  (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hp)

theorem pack_bit (hp : p < w) (f : ℕ → ℕ) (n j : ℕ) :
    (pack w f n).testBit (j * w + p) = if j < n then (f j).testBit p else false := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, mask,
      Nat.testBit_two_pow_sub_one, ih]
    rcases lt_trichotomy j n with h | rfl | h
    · have hl := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hl
      simp [h, Nat.lt_succ_of_lt h, show ¬n * w ≤ j * w + p by omega]
    · simp [hp]
    have hl := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at hl
    simp [show ¬j < n by omega, show ¬j < n + 1 by omega,
      show ¬j * w + p - n * w < w by omega]

end ConductorDescent.DigitCheck
