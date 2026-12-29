module

public import RFT31RigidOrthogonality

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

/-- Integer residues from one to twelve. -/
abbrev units12 : Finset ℕ := (Finset.range 13).erase 0

theorem size12 : units12.card = 12 := by
  rw [units12, Finset.card_erase_of_mem (show 0 ∈ Finset.range 13 by decide),
    Finset.card_range]

theorem omitted {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (w : Word) (ξ : ℂ) (k : Time) :
    fromLags w ξ (ω ^ powerIndex 0) k =
      if k.val % 2 = 0 then fromLags w ξ ω 0 else fromLags w ξ ω 13 := by
  have hp : (ω ^ powerIndex 0) ^ k.val = (parity k : ℂ) := by
    rw [lift_zero hω, parity_cast]
  by_cases he : k.val % 2 = 0
  · simp only [fromLags, hp, parity, ite_eq_left he, Int.cast_one, ZMod.val_zero, pow_zero]
  · simp only [fromLags, hp, parity, ite_eq_right he, Int.cast_neg, Int.cast_one,
      show (13 : Time).val = 13 from rfl, half_root hω]

theorem trace_label {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (w : Word) (ξ : ℂ)
    (hz : fromLags w ξ ω 0 = 1) (ha : fromLags w ξ ω 13 = 27)
    (hc : autocorrelation w ξ 13 = -1) (k : Time) :
    (∑ t ∈ units12, fromLags w ξ (ω ^ powerIndex t) k) =
      12 * (27 - (if k = 0 then (26 : ℂ) else 0)) := by
  by_cases h₀ : k = 0
  · subst k
    have he (t : ℕ) : fromLags w ξ (ω ^ powerIndex t) 0 = 1 := by
      simpa only [fromLags, ZMod.val_zero, pow_zero, one_pow] using hz
    norm_num [he, Finset.sum_const, size12, nsmul_eq_mul]
  rw [ite_eq_right h₀]
  by_cases h₁ : k = 13
  · subst k
    have he (t : ℕ) : fromLags w ξ (ω ^ powerIndex t) 13 = 27 := by
      simpa only [fromLags, show (13 : Time).val = 13 from rfl, lift_half hω,
        half_root hω] using ha
    norm_num [he, Finset.sum_const, size12, nsmul_eq_mul]
  rw [units12, Finset.sum_erase_eq_sub (show 0 ∈ Finset.range 13 by decide),
    complete_trace hω w ξ k (interior_label k h₀ h₁), omitted hω, zero_lag, hc, hz, ha,
    parity_cast]
  by_cases he : k.val % 2 = 0 <;> norm_num [parity, he]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
