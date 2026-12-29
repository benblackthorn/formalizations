module

public import BHP3ListedPair
public import BHP3SpectralSplit

import Mathlib.Algebra.BigOperators.Fin

public section

namespace BHP3Rect.Spectrum.Listed
open Polynomial BHP3CRT.Cubic

variable {t : ℂ} {v : Fin 3 → ℂ}

private theorem factor {A B G : ℂ} (H : Shape A B G v) :
    (∏ i : Fin 3, ((X : ℂ[X]) - C (v i))) =
      C ((2 : ℂ)⁻¹) * (2*X^3 - C A*X^2 - C B*X + 2*C G) := by
  have e₁ : 2 * (C (v 0) + C (v 1) + C (v 2)) = (C A : ℂ[X]) := by
    simpa [map_ofNat] using congrArg (fun z : ℂ => (C z : ℂ[X])) H.first
  have e₂ : 2 * (C (v 0)*C (v 1) + C (v 0)*C (v 2) + C (v 1)*C (v 2)) =
      -(C B : ℂ[X]) := by
    simpa [map_ofNat] using congrArg (fun z : ℂ => (C z : ℂ[X])) H.second
  have e₃ : C (v 0)*C (v 1)*C (v 2) = -(C G : ℂ[X]) := by
    simpa using congrArg (fun z : ℂ => (C z : ℂ[X])) H.third
  have e : 2 * (∏ i : Fin 3, ((X : ℂ[X]) - C (v i))) =
      2*X^3 - C A*X^2 - C B*X + 2*C G := by
    rw [Fin.prod_univ_three]
    linear_combination -((X : ℂ[X])^2)*e₁ + (X : ℂ[X])*e₂ - 2*e₃
  have r : C ((2 : ℂ)⁻¹)*2 = (1 : ℂ[X]) := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (fun z : ℂ => (C z : ℂ[X])) (inv_mul_cancel₀ two_ne)
  rw [← e, ← mul_assoc, r, one_mul]

theorem generic_factors (H : Generic t v) :
    (∏ i : Fin 3, ((X : ℂ[X]) - C (v i))) = g (2 : ℂ)⁻¹ t := by
  rw [factor H]
  simp only [g, generic2, map_add, map_pow]
  ring1

theorem special_factors (ht : t^5 = 1) (H : Generic t v) :
    (∏ i : Fin 3, ((X : ℂ[X]) - C (t^2*v i))) = s (2 : ℂ)⁻¹ (t^4) := by
  rw [factor (partner ht H)]
  simp only [s, special2, map_add, map_pow, map_one]

end BHP3Rect.Spectrum.Listed
