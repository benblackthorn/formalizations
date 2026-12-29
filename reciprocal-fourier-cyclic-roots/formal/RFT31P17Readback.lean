module

public import RFT31P17Lag
import RFT31RigidSigns

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

theorem parameter_root {m : ℕ} {t : ℂ} (ht : IsPrimitiveRoot t m) (b : Bool) :
    IsPrimitiveRoot (parameter b t) m := by
  cases b
  · exact ht
  · exact ht.inv

theorem conjugate_sample {ξ u : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ 3)
    (hu : IsPrimitiveRoot u m) (hm : 0 < m) (j : Time) :
    (starRingEnd ℂ) (sample ξ u j) = sample (ξ ^ 2) u⁻¹ j := by
  have hc : (starRingEnd ℂ) ξ = ξ ^ 2 := by
    apply mul_left_cancel₀ (hξ.ne_zero (by decide))
    rw [RigidTrace.unit_conj hξ (by decide), ← pow_succ']
    exact hξ.pow_eq_one.symm
  have ha : (starRingEnd ℂ) u = u⁻¹ := by
    apply mul_left_cancel₀ (hu.ne_zero hm.ne')
    rw [RigidTrace.unit_conj hu hm.ne', mul_inv_cancel₀ (hu.ne_zero hm.ne')]
  have hb : (starRingEnd ℂ) (bit u j) = bit u⁻¹ j := by
    unfold bit
    split
    · exact ha
    · exact map_one _
  rw [sample, sample, map_mul, map_pow, hc, hb]

theorem conjugate_time {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k : Time) :
    (starRingEnd ℂ) (ω ^ k.val) = ω ^ (26 - k.val) := by
  apply mul_left_cancel₀ (pow_ne_zero k.val (hω.ne_zero (by decide)))
  rw [RigidTrace.unit_conj_power (RigidTrace.unit_conj hω (by decide)), ← pow_add,
    Nat.add_sub_of_le k.val_lt.le, hω.pow_eq_one]

theorem positive_eq (b : Bool) (ξ ω t : ℂ) (k : Time) :
    positive b ξ ω t k = amplitude ξ (parameter b t) (ω ^ k.val) := by
  simp only [positive, amplitude, letter_eq]

theorem power_eq (b : Bool) {m : ℕ} {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26)
    (ht : IsPrimitiveRoot t m) (hm : 0 < m) :
    power b ξ ω t = weight ξ ω (parameter b t) (parameter b t)⁻¹ := by
  funext k
  rw [power, positive_eq, weight]
  have h := conjugate_sample hξ (parameter_root ht b) hm
  simp only [amplitude, map_sum, map_mul, map_pow, h,
    show (starRingEnd ℂ) ω ^ k.val = ω ^ (26 - k.val) by
      rw [← map_pow, conjugate_time hω k]]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
