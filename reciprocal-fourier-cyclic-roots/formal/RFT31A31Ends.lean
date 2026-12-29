module

public import RFT31A31Cross

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

theorem endpoints31 {q : ℂ} (hq : IsPrimitiveRoot q 12) :
    (constantPart q 1 = 1 ∧ crossPart q 1 = 0) ∧
    (constantPart q (-1) = 27 ∧ crossPart q (-1) = 0) := by
  have c := colour_pair hq
  have gPos : low q 1 = 0 := by
    simp only [low, dBlock, eBlock, fBlock, one_pow]
    ring
  have gNeg : low q (-1) = 0 := by
    simp only [low, dBlock, eBlock, fBlock, neg_sq, one_pow]
    linear_combination -6 * c.uv_sum
  have hPos : high q 1 = -1 := by
    simp only [high, qBlock, one_pow]
    linear_combination 3 * c.uv_sum
  have hNeg : high q (-1) = -3 * skew31 q := by
    simp only [high, skew31, qBlock, neg_sq, one_pow]
    ring
  have hd : (skew31 q)^2 = -3 := c.square
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp [constantPart, gPos, hPos]
  · simp [crossPart, gPos]
  · rw [constantPart, gNeg, hNeg, star_mul, star_skew31 hq]
    norm_num
    linear_combination -9 * hd
  · simp [crossPart, gNeg]

theorem zero_lag {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) (l : Bool) :
    lagAt p31A q ω z (frequency (0,l)) = if l then 27 else 1 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := endpoints31 hq
  rw [lag_A31 hq hω hz]
  cases l <;> simp [node, a, b, c, d]

/-- The original phase is v=q³z. The variable z itself need not
be on the unit circle in this identity. -/
theorem phase_product {q z : ℂ} (hq : IsPrimitiveRoot q 12) (D C : ℂ) :
    27 + skew31 q * D + (z/q) * (q^4 * skew31 q * C) +
      (z/q)⁻¹ * star (q^4 * skew31 q * C) =
    27 + skew31 q * (D + ((q^3*z) * C - (q^3*z)⁻¹ * star C)) := by
  have hp : z/q * q^4 = q^3*z := by
    rw [div_eq_mul_inv, show q^4 = q*q^3 from pow_succ' q 3]
    linear_combination (z*q^3) * inv_mul_cancel₀ (hq.ne_zero (by decide))
  have hi : (z/q)⁻¹ * star (q^4) = (q^3*z)⁻¹ := by
    have hq₁ : ‖q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (by decide)
    have hq₄ : ‖q^4‖ = 1 := by rw [norm_pow, hq₁, one_pow]
    have hi₄ : star (q^4) = (q^4)⁻¹ := (Complex.inv_eq_conj hq₄).symm
    rw [hi₄, ← hp, mul_inv_rev, mul_comm]
  rw [star_mul, star_mul, star_skew31 hq]
  linear_combination (skew31 q*C)*hp - (skew31 q*star C)*hi

end RFT31.OriginalSix.Pilot
