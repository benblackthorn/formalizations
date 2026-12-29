module

public import RFT31RigidAverage

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

/-- Target one at frequency zero and 27 elsewhere. -/
noncomputable abbrev target (k : Time) : ℂ := 27 - (if k = 0 then 26 else 0)

/-- Alternating multiple of thirteen away from zero and the half-period. -/
noncomputable abbrev tilt (k : Time) : ℂ :=
  if k = 0 ∨ k = 13 then 0 else 13 * (-1 : ℂ) ^ k.val

/-- Twelve target contributions corrected by the half-period autocorrelation. -/
noncomputable abbrev correction (w : Word) (ξ : ℂ) (k : Time) : ℂ :=
  12 * target k + tilt k * (autocorrelation w ξ 13 + 1)

/-- Retain the exact half-period error, not a pointwise −1 assumption. -/
theorem split_time (hω : IsPrimitiveRoot ω 26)
    (hz : fromLags w ξ ω 0 = 1) (ha : fromLags w ξ ω 13 = 27) (k : Time) :
    (∑ t ∈ units12, fromLags w ξ (ω ^ powerIndex t) k) = correction w ξ k := by
  by_cases h₀ : k = 0
  · subst k
    have he (t : ℕ) : fromLags w ξ (ω ^ powerIndex t) 0 = 1 := by
      simpa only [fromLags, ZMod.val_zero, pow_zero, one_pow] using hz
    norm_num [he, Finset.sum_const, size12, nsmul_eq_mul, correction, target, tilt]
  by_cases h₁ : k = 13
  · subst k
    have he (t : ℕ) : fromLags w ξ (ω ^ powerIndex t) 13 = 27 := by
      simpa only [fromLags, show (13 : Time).val = 13 from rfl, lift_half hω,
        half_root hω] using ha
    norm_num [he, Finset.sum_const, size12, nsmul_eq_mul, correction, target, tilt, h₀]
  rw [units12, Finset.sum_erase_eq_sub (show 0 ∈ Finset.range 13 by decide),
    complete_trace hω w ξ k (interior_label k h₀ h₁), omitted hω, zero_lag, hz, ha,
    correction, target, ite_eq_right h₀, tilt, ite_eq_right (not_or.mpr ⟨h₀, h₁⟩), parity_cast]
  by_cases he : k.val % 2 = 0 <;> norm_num [parity, he] <;> ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
