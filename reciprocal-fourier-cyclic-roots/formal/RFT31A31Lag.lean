module

public import RFT31A31Height
public import Mathlib.Analysis.Complex.Basic

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- L=G·conj(G)+H·conj(H) and B=H·conj(G), with G lower and H upper. -/
@[expose] def constantPart (q w : ℂ) : ℂ :=
  low q w * star (low q w) + high q w * star (high q w)

/-- High amplitude times the conjugate low amplitude. -/
@[expose] def crossPart (q w : ℂ) : ℂ := high q w * star (low q w)

private theorem reciprocal_height {q w : ℂ} (hq : ‖q‖ = 1) (hw : ‖w‖ = 1) :
    low q⁻¹ w⁻¹ = star (low q w) ∧ high q⁻¹ w⁻¹ = star (high q w) := by
  change low q⁻¹ w⁻¹ = starRingEnd ℂ (low q w) ∧
    high q⁻¹ w⁻¹ = starRingEnd ℂ (high q w)
  rw [Complex.inv_eq_conj hq, Complex.inv_eq_conj hw]
  constructor <;> simp only [low, high, qBlock, dBlock, eBlock, fBlock,
    map_add, map_neg, map_one, map_mul, map_pow]

private theorem multiply_heights (q w t : ℂ) (ht : t ≠ 0) :
    (high q w + t⁻¹ * low q w) * (star (high q w) + t * star (low q w)) =
    constantPart q w + t * crossPart q w + t⁻¹ * star (crossPart q w) := by
  unfold constantPart crossPart
  rw [star_mul, star_star]
  linear_combination (low q w * star (low q w)) * (inv_mul_cancel₀ ht)

theorem at_label {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) (k : Label) :
    lagAt p31A q ω z k =
      constantPart q (ω ^ k.val) + (z/q) * crossPart q (ω ^ k.val) +
      (z/q)⁻¹ * star (crossPart q (ω ^ k.val)) := by
  have hnq : ‖q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (by norm_num)
  have hnω : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one (by norm_num)
  have hnw : ‖ω ^ k.val‖ = 1 := by rw [norm_pow, hnω, one_pow]
  have h6 := colour_six hq
  have hi : (q⁻¹)^6 = -1 := by simp [inv_pow, h6]
  have ht : z/q ≠ 0 := div_ne_zero hz (hq.ne_zero (by norm_num))
  have h₁ : q/z = (z/q)⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have h₂ : q⁻¹/z⁻¹ = z/q := by simp only [div_eq_mul_inv, inv_inv]; ring
  obtain ⟨g,h⟩ := reciprocal_height hnq hnw
  rw [positive_product, row_wave h6, row_wave hi, g, h, h₁, h₂]
  exact multiply_heights q (ω ^ k.val) (z/q) ht

/-- Every original membership bit is kept. The negative-power coefficient
conjugates only B; z may be any nonzero complex number. -/
theorem lag_A31 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) (a : Slot) (l : Bool) :
    lagAt p31A q ω z (frequency (a,l)) =
      constantPart q (node (ω^2) a l) + (z/q) * crossPart q (node (ω^2) a l) +
      (z/q)⁻¹ * star (crossPart q (node (ω^2) a l)) := by
  rw [at_label hq hω hz, frequency_power hω]

end RFT31.OriginalSix.Pilot
