module

public import RFSVFiniteSelector

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B]

open Filter Topology

variable [Module.Finite ℂ[X] B] {χ₀ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ} {b : B}

theorem Marked.not_pole (h : Marked χ₀ b) (v : B) (hv : observe χ₀ v ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, Chosen b χ → observe χ v ≠ 0 := by
  filter_upwards [h.lower v hv] with ε hs
  intro χ hχ
  exact norm_pos_iff.mp (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hv)) (hs χ hχ))

/-- Denominators are controlled only on the chosen part. The exponent and
numerator may vary with the coordinate but not with the parameter. -/
theorem Marked.ratio (h : Marked χ₀ b) (v : B) (hv : observe χ₀ v ≠ 0)
    (m : ℕ) (y : B) (p : ℂ) (hp : p * observe χ₀ v ^ m = observe χ₀ y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, Chosen b χ →
      ∀ q : ℂ, q * observe χ v ^ m = observe χ y → ‖q - p‖ < δ := by
  let d := y - algebraMap ℂ B p * v ^ m
  let c := ‖observe χ₀ v‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hv)
  have hz : observe χ₀ d = 0 := by
    dsimp only [d]
    rw [map_sub, _root_.map_mul, observe_scalar, _root_.map_pow, hp, sub_self]
  filter_upwards [h.lower v hv, h.close d _ (mul_pos hδ (pow_pos hc m))] with ε hl hs
  intro χ hχ q hq
  have hd := hs χ hχ
  rw [hz, sub_zero] at hd
  dsimp only [d] at hd
  rw [map_sub, _root_.map_mul, observe_scalar, _root_.map_pow, ← hq, ← sub_mul,
    norm_mul, norm_pow] at hd
  by_contra hn
  exact (not_le.mpr hd) (mul_le_mul (le_of_not_gt hn)
    (pow_le_pow_left₀ hc.le (hl χ hχ) m) (pow_nonneg hc.le m) (norm_nonneg _))

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
