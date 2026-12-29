module

public import RFT31P17Readback
import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

theorem unit_product {t : ℂ} (ht : ‖t‖ = 1) : t * (starRingEnd ℂ) t = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
  norm_num

theorem unit_inverse {t : ℂ} (ht : ‖t‖ = 1) : (starRingEnd ℂ) t = t⁻¹ := by
  have hn : t ≠ 0 := by
    intro he
    rw [he, norm_zero] at ht
    exact zero_ne_one ht
  apply mul_left_cancel₀ hn
  rw [unit_product ht, mul_inv_cancel₀ hn]

theorem signed_unit (b : Bool) {t : ℂ} (ht : ‖t‖ = 1) : ‖parameter b t‖ = 1 := by
  cases b <;> simp [parameter, ht]

theorem sample_at_unit {ξ u : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (hu : ‖u‖ = 1) (j : Time) :
    (starRingEnd ℂ) (sample ξ u j) = sample (ξ ^ 2) u⁻¹ j := by
  have hc : (starRingEnd ℂ) ξ = ξ ^ 2 := by
    apply mul_left_cancel₀ (hξ.ne_zero (by decide))
    rw [RigidTrace.unit_conj hξ (by decide), ← pow_succ']
    exact hξ.pow_eq_one.symm
  have hb : (starRingEnd ℂ) (bit u j) = bit u⁻¹ j := by
    unfold bit
    split
    · exact unit_inverse hu
    · exact map_one _
  rw [sample, sample, map_mul, map_pow, hc, hb]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
