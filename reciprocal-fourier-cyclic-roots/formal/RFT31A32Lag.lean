module

public import RFT31A32Height

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- Sum of the squared moduli of the two family 32 amplitudes. -/
@[expose] def constantPart32 (p w : ℂ) : ℂ :=
  low32 p w * star (low32 p w) + high32 p w * star (high32 p w)

/-- High amplitude times the conjugate low amplitude in family 32. -/
@[expose] def crossPart32 (p w : ℂ) : ℂ := high32 p w * star (low32 p w)

private theorem reciprocal32 {p w : ℂ} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) :
    low32 p⁻¹ w⁻¹ = star (low32 p w) ∧ high32 p⁻¹ w⁻¹ = star (high32 p w) := by
  change low32 p⁻¹ w⁻¹ = starRingEnd ℂ (low32 p w) ∧
    high32 p⁻¹ w⁻¹ = starRingEnd ℂ (high32 p w)
  rw [Complex.inv_eq_conj hp, Complex.inv_eq_conj hw]
  constructor <;> simp only [low32, high32, qBlock, dBlock, eBlock, fBlock,
    map_add, map_neg, map_one, map_mul, map_pow]

private theorem multiply32 (p w t : ℂ) (ht : t ≠ 0) :
    (high32 p w + t⁻¹ * low32 p w) * (star (high32 p w) + t * star (low32 p w)) =
    constantPart32 p w + t * crossPart32 p w + t⁻¹ * star (crossPart32 p w) := by
  unfold constantPart32 crossPart32
  rw [star_mul, star_star]
  linear_combination (low32 p w * star (low32 p w)) * (inv_mul_cancel₀ ht)

/-- Upper times conjugate lower is multiplied by z/q⁵. The reciprocal
letter uses z⁻¹ regardless of the norm of the parameter. -/
theorem lag_A32 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) (a : Slot) (l : Bool) :
    let p := q^5
    let w := node (ω^2) a l
    lagAt p32A q ω z (frequency (a,l)) =
      constantPart32 p w + (z/p)*crossPart32 p w + (z/p)⁻¹*star (crossPart32 p w) := by
  have hnq : ‖q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (by decide)
  have hnω : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one (by decide)
  have hnw : ‖ω^(frequency (a,l)).val‖ = 1 := by rw [norm_pow, hnω, one_pow]
  have hnp : ‖q^5‖ = 1 := by rw [norm_pow, hnq, one_pow]
  have h6 := colour_six hq
  have hi : (q⁻¹)^6 = -1 := by simp [inv_pow, h6]
  have hj : (q⁻¹)^12 = 1 := by rw [inv_pow,hq.pow_eq_one,inv_one]
  have ht : z/q^5 ≠ 0 := div_ne_zero hz (pow_ne_zero 5 (hq.ne_zero (by decide)))
  have h₁ : q^5/z = (z/q^5)⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have h₂ : (q^5)⁻¹/z⁻¹ = z/q^5 := by simp only [div_eq_mul_inv, inv_inv]; ring
  obtain ⟨g,h⟩ := reciprocal32 hnp hnw
  dsimp only
  rw [positive_product, row_wave32 hq.pow_eq_one h6, row_wave32 hj hi,
    inv_pow, g, h, h₁, h₂, multiply32 _ _ _ ht, frequency_power hω]

end RFT31.OriginalSix.Pilot
