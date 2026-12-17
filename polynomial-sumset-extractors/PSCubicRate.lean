module

public import PolynomialSums

/-! Explicit bias and failure exponents for a tuple of cubics. -/

public section
namespace PolynomialSums

private theorem joint_error {m b : ℕ} (hm : 2 * m ≤ b) :
    ((2 : ℝ) ^ m - 1) / 2 ^ (b + 1) ≤ 1 / 2 ^ (m + 1) := by
  rw [div_le_div_iff₀ (pow_pos zero_lt_two _) (pow_pos zero_lt_two _), one_mul]
  calc
    _ ≤ (2 : ℝ) ^ m * 2 ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (pow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (m + (m + 1)) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)

/-- Doubling the extraction constant covers both the output length and the failure
exponent. For `2 * m ≤ b`, the joint error is at most `2^(-m-1)`. -/
theorem cubic_rate_of_extraction : CubicExtraction → CubicRate := by
  rintro ⟨C, hC, extract⟩
  have hdouble : 0 < 2 * C := by omega
  refine ⟨2 * C, hdouble, ?_⟩
  intro n k h m hk hkn _ b t hm hmb
  have hsq : 2 * C * n * b ≤ (k - h) ^ 2 := Nat.mul_div_le _ _
  have hmt : m ≤ t := by
    apply (Nat.le_div_iff_mul_le hdouble).mpr
    rw [Nat.mul_comm]
    calc
      2 * C * m ≤ 2 * C * n * b :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (by omega)
      _ ≤ (k - h) ^ 2 := hsq
      _ ≤ (k - h) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨joint_error hmb, extract n k b h m t hk hkn (by omega) ?_ ?_⟩
  · exact (Nat.mul_le_mul_right b (Nat.mul_le_mul_right n (by omega))).trans hsq
  · calc
      C * (m + t) ≤ C * (t + t) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hmt _)
      _ = 2 * C * t := by rw [Nat.mul_add, Nat.mul_assoc, two_mul]
      _ ≤ (k - h) ^ 3 := Nat.mul_div_le _ _

end PolynomialSums
