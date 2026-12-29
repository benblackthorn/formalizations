module

public import BHP3ListedRoute

import Mathlib.Data.Fintype.BigOperators

public section

namespace BHP3Rect.Spectrum.Listed
open Polynomial

variable {z : ℂ} {r w : Fin 3 → ℂ}

theorem moving_prod (hz : z^5 = 1) (hr : Generic z r) (hw : Generic (z^2) w) :
    (∏ d : Dir, ((X : ℂ[X]) - C (moving z r w d false))) = orbit z (g (2 : ℂ)⁻¹) ∧
    (∏ d : Dir, ((X : ℂ[X]) - C (moving z r w d true))) = orbit z (s (2 : ℂ)⁻¹) := by
  constructor
  · rw [Fintype.prod_prod_type, ← (route_prod hz (g (2 : ℂ)⁻¹)).1]
    apply Finset.prod_congr rfl
    intro u _
    simp only [moving, Bool.false_eq_true, ite_false]
    exact generic_factors (routed hz hr hw u)
  · rw [Fintype.prod_prod_type, ← (route_prod hz (s (2 : ℂ)⁻¹)).2]
    apply Finset.prod_congr rfl
    intro u _
    simp only [moving, ite_true]
    exact special_factors (param_fifth hz u) (routed hz hr hw u)

/-- Multiplicity four for a moving root and two for its phase-shifted partner. -/
@[expose] def movingMult (b : Bool) : ℕ := if b then 2 else 4

private theorem squared (f : Dir → ℂ[X]) :
    (∏ i, (f i)^2) = (∏ i, f i)^2 := by
  simp only [pow_two, Finset.prod_mul_distrib]

private theorem fourth (f : Dir → ℂ[X]) :
    (∏ i, (f i)^4) = (∏ i, f i)^4 := by
  rw [show (4 : ℕ) = 2*2 by decide]
  simp only [pow_mul, pow_two, Finset.prod_mul_distrib]

theorem moving_weighted (hz : z^5 = 1) (hr : Generic z r) (hw : Generic (z^2) w) :
    (∏ j : Dir × Bool, ((X : ℂ[X]) - C (moving z r w j.1 j.2))^movingMult j.2) =
      (orbit z (g (2 : ℂ)⁻¹))^4 * (orbit z (s (2 : ℂ)⁻¹))^2 := by
  obtain ⟨a,b⟩ := moving_prod hz hr hw
  rw [Fintype.prod_prod_type]
  simp only [bool_prod, Finset.prod_mul_distrib]
  change (∏ i, ((X : ℂ[X]) - C (moving z r w i false))^4) *
    (∏ i, ((X : ℂ[X]) - C (moving z r w i true))^2) = _
  rw [fourth, squared, a, b]

end BHP3Rect.Spectrum.Listed
