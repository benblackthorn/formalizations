module

public import ConductorDescent.Applications.TwinSystem

/-!
# Choosing the positive simple sites

Expand every fixed-cardinality mask by the number of
records in the window. At a single record the expanded
bits then reproduce exactly the original choice.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

variable {w p n k i o : ℕ}

private theorem bound (hp : p < w) (j u : ℕ) :
    j * w + p < w * u ↔ j < u := by
  refine ⟨fun h => ?_, field_bound hp⟩
  by_contra! hn
  have hh := Nat.mul_le_mul_right w hn
  rw [Nat.mul_comm u w] at hh
  omega

theorem spread_bit (hp : p < w) :
    (spread w n k i).testBit (o * w + p) = (Solo.chooseMask n k i).testBit o := by
  induction n generalizing k o with
  | zero => rw [spread, Solo.chooseMask]; simp
  | succ n ih =>
    rw [spread, Solo.chooseMask, Nat.testBit_or, Nat.testBit_or, ih,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases ho : o < Solo.weightCard n k
    · simp [((bound hp _ _).mpr ho).not_ge, ho.not_ge]
    have hg := le_of_not_gt ho
    have hh := le_of_not_gt (mt (bound hp _ _).mp ho)
    have he : o * w + p - w * Solo.weightCard n k = (o - Solo.weightCard n k) * w + p := by
      rw [Nat.sub_mul, Nat.mul_comm (Solo.weightCard n k) w]
      have := Nat.mul_le_mul_right w hg
      rw [Nat.mul_comm (Solo.weightCard n k) w] at this
      omega
    simp only [hh, hg, decide_true, Bool.true_and, he]
    split_ifs <;> simp only [Nat.zero_testBit, DigitCheck.mask,
      Nat.testBit_two_pow_sub_one, bound hp, ih]

end ConductorDescent.Twin
