module

public import RFT31OrbitRecoding

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem spectral_recoding (w : Word) {ξ ω : ℂ}
    (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    {s : Phase} (hs : IsUnit s) {u : Time} (hu : IsUnit u) (r k : Time) :
    energy (recode w s u r) ξ ω k = energy w (ξ ^ s.val) ω (u⁻¹ * k) := by
  rw [fourier _ hξ hω, fourier _ (scaled_root hξ hs) hω]
  refine Fintype.sum_equiv (scale u hu) _ _ ?_
  intro h
  have e : u⁻¹ * k * (u * h) = k * h := by
    rw [mul_assoc, mul_left_comm k u, ← mul_assoc, ZMod.inv_mul_of_unit u hu, one_mul]
  change autocorrelation (recode w s u r) ξ h * (ω ^ k.val) ^ h.val =
    autocorrelation w (ξ ^ s.val) (u * h) * (ω ^ (u⁻¹ * k).val) ^ (u * h).val
  rw [lag_recoding w hξ s hu, ← rescale hω.pow_eq_one k h,
    ← rescale hω.pow_eq_one (u⁻¹ * k) (u * h), e]

theorem both_roots (w : Word) {ξ ω : ℂ}
    (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    {s : Phase} (hs : IsUnit s) {u : Time} (hu : IsUnit u) (r : Time) :
    energy (recode w s u r) ξ ω = energy w (ξ ^ s.val) (ω ^ (u⁻¹).val) := by
  funext k
  rw [spectral_recoding w hξ hω hs hu]
  unfold energy amplitude
  rw [rescale hω.pow_eq_one u⁻¹ k]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
