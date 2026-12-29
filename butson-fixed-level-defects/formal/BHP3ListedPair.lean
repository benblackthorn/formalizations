module

public import BHP3ListedTriple

public section

/- Generic inversion and the generic-to-special pairing. Scaling
a generic root by t² takes it to the special cubic at t⁴, not t. -/
namespace BHP3Rect.Spectrum.Listed

variable {t : ℂ} {v : Fin 3 → ℂ}

private theorem inv_two (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹*y⁻¹*(x*y) = 1 := by
  calc
    _ = (x⁻¹*x)*(y⁻¹*y) := by ring1
    _ = _ := by rw [inv_mul_cancel₀ hx, inv_mul_cancel₀ hy, one_mul]

theorem inverse (ht : t^5 = 1) (H : Generic t v) :
    Generic (t^4) (fun i => (v i)⁻¹) := by
  have e : (t^4 + (t^4)^2) * t^3 = t + t^2 := by
    linear_combination (t^2 + t*(t^5+1)) * ht
  have m := entries ht H
  have hp := mul_ne_zero (mul_ne_zero (m 0) (m 1)) (m 2)
  have e₀ := inv_mul_cancel₀ (m 0)
  have e₁ := inv_mul_cancel₀ (m 1)
  have e₂ := inv_mul_cancel₀ (m 2)
  have u := inv_two _ _ (m 0) (m 1)
  have w := inv_two _ _ (m 0) (m 2)
  have y := inv_two _ _ (m 1) (m 2)
  constructor
  · apply mul_right_cancel₀ hp
    calc
      _ = 2*(v 0*v 1 + v 0*v 2 + v 1*v 2) := by
        linear_combination 2*v 1*v 2*e₀ + 2*v 0*v 2*e₁ + 2*v 0*v 1*e₂
      _ = _ := by rw [H.second, H.third, mul_neg, e]
  · apply mul_right_cancel₀ hp
    calc
      _ = 2*(v 0 + v 1 + v 2) := by
        linear_combination 2*v 2*u + 2*v 1*w + 2*v 0*y
      _ = _ := by rw [H.first, H.third, neg_mul_neg, e]
  · apply mul_right_cancel₀ hp
    calc
      _ = (1 : ℂ) := by linear_combination ((v 2)⁻¹ * v 2) * u + e₂
      _ = _ := by
        rw [H.third, neg_mul_neg]
        linear_combination -(t^10 + t^5 + 1) * ht

theorem partner (ht : t^5 = 1) (H : Generic t v) :
    Shape (t^4 + (t^4)^2) (1 + (t^4)^4) (t^4) (fun i => t^2 * v i) := by
  constructor
  · linear_combination t^2 * H.first - t^3 * ht
  · linear_combination t^4 * H.second + (t^6 * (t^5 + 1) - 1) * ht
  · linear_combination t^6 * H.third - t^4 * ht

end BHP3Rect.Spectrum.Listed
