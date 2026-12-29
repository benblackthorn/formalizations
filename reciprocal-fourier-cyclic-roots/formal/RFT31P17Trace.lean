module

public import RFT31P17Spectrum
public import RFT31RigidAverage
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

open RigidTrace

/-- The 13-term trace includes one omitted nonautomorphism. -/
theorem raw_trace {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (a : Time → ℂ) (k : Time) (hk : k.val.Coprime 13) :
    (∑ t ∈ Finset.range 13, transform a (ω ^ powerIndex t) k) =
      a 0 * 13 + a 13 * (13 * (-1 : ℂ) ^ k.val) := by
  unfold transform
  rw [Finset.sum_comm]
  have closed (h : Time) := lag_trace hω k h hk
  simp only [← Finset.mul_sum, closed]
  simp [mul_add, mul_ite, Finset.sum_add_distrib]

theorem removed {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (a : Time → ℂ) (k : Time) :
    transform a (ω ^ powerIndex 0) k =
      if k.val % 2 = 0 then transform a ω 0 else transform a ω 13 := by
  have hp : (ω ^ powerIndex 0) ^ k.val = (parity k : ℂ) := by
    rw [lift_zero hω, parity_cast]
  by_cases he : k.val % 2 = 0
  · simp only [transform, hp, parity, ite_eq_left he, Int.cast_one, ZMod.val_zero, pow_zero]
  · simp only [transform, hp, parity, ite_eq_right he, Int.cast_neg, Int.cast_one,
      show (13 : Time).val = 13 from rfl, half_root hω]

theorem one_label {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (a : Time → ℂ) (hz : transform a ω 0 = 1) (ha : transform a ω 13 = 27)
    (hd : a 0 = 26) (hc : a 13 = -1) (k : Time) :
    (∑ t ∈ units12, transform a (ω ^ powerIndex t) k) =
      12 * (27 - (if k = 0 then (26 : ℂ) else 0)) := by
  by_cases h₀ : k = 0
  · subst k
    have he (t : ℕ) : transform a (ω ^ powerIndex t) 0 = 1 := by
      simpa only [transform, ZMod.val_zero, pow_zero, one_pow] using hz
    norm_num [he, Finset.sum_const, size12, nsmul_eq_mul]
  rw [ite_eq_right h₀]
  by_cases h₁ : k = 13
  · subst k
    have he (t : ℕ) : transform a (ω ^ powerIndex t) 13 = 27 := by
      simpa only [transform, show (13 : Time).val = 13 from rfl, lift_half hω,
        half_root hω] using ha
    norm_num [he, Finset.sum_const, size12, nsmul_eq_mul]
  rw [units12, Finset.sum_erase_eq_sub (show 0 ∈ Finset.range 13 by decide),
    raw_trace hω a k (interior_label k h₀ h₁), removed hω, hd, hc, hz, ha, parity_cast]
  by_cases he : k.val % 2 = 0 <;> norm_num [parity, he]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
