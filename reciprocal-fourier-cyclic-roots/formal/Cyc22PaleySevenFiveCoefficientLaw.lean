module

public import Cyc22PaleySevenFiveReadCoeffs

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Constraints on both colors. The linear sign remains tied to
the ordered layers, and the quadratic coefficient is a unit. -/
structure Balanced (a b c d e : F) : Prop where
  unit : a ≠ 0
  second : b^2 = -5*a^3
  constant : c = -4*a^2
  sign : d = -b
  same : e = c

variable {a b c d e w u v : F}

theorem eliminate_constant
    (h₈ : b+d+v = 0)
    (h₆ : a*(b+d) + (-2*a)*(b+d) + v*(2*a) = 0)
    (h₅ : a*(c+e)+b*d + (-2*a)*(a^2+c+e) + v*(b+d) = 0)
    (h₂ : (-2*a)*(b*e+c*d) + v*(a*(c+e)+b*d) = 0) : v = 0 := by
  have hv : 3*a*v = 0 := by linear_combination h₆ + a*h₈
  by_contra h
  have ha := (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right h)).resolve_left
    (by decide : (3:F) ≠ 0)
  have ht : a*(c+e)+b*d = 0 := by
    have : v*(a*(c+e)+b*d) = 0 := by linear_combination h₂ + 2*(b*e+c*d)*ha
    exact (mul_eq_zero.mp this).resolve_left h
  have hs : b+d = 0 := by
    have : v*(b+d) = 0 := by linear_combination h₅ - ht + 2*(a^2+c+e)*ha
    exact (mul_eq_zero.mp this).resolve_left h
  rw [hs,zero_add] at h₈
  exact h h₈

theorem balanced_coeffs
    (h : ∀ i : ℕ, i ≤ 10 →
      sweep a (b+d) (a^2+c+e) (a*(b+d)) (a*(c+e)+b*d) (b*e+c*d) (c*e) w u v i = 0) :
    Balanced a b c d e := by
  have hw : w = 0 := h 10 (by decide)
  have hu : 2*a+u = 0 := h 9 (by decide)
  have hu' : u = -2*a := by linear_combination hu
  have h₈ := h 8 (by decide)
  have h₇ := h 7 (by decide)
  have h₆ := h 6 (by decide)
  have h₅ := h 5 (by decide)
  have h₄ := h 4 (by decide)
  have h₂ := h 2 (by decide)
  have h₁ := h 1 (by decide)
  simp only [sweep,hw,hu',zero_mul,add_zero,zero_add] at h₈ h₇ h₆ h₅ h₄ h₂ h₁
  have hv : v = 0 := eliminate_constant h₈ h₆ h₅ h₂
  have hd : d = -b := by linear_combination h₈ - hv
  have ha : a ≠ 0 := by
    intro ht
    rw [ht,hv] at h₁
    simp at h₁
  have hce : c+e = 3*a^2 := by linear_combination h₇
  rw [hd,hv] at h₅ h₄
  have hb : b^2 = -5*a^3 := by linear_combination -h₅ - a*hce
  have hb₀ : b ≠ 0 := by
    intro ht
    have hn := mul_ne_zero (by decide : (-5:F) ≠ 0) (pow_ne_zero 3 ha)
    exact hn (hb.symm.trans (by simp [ht]))
  have he : e = c := by
    have : b*(e-c) = 0 := by linear_combination h₄
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb₀)
  rw [he] at hce
  refine ⟨ha,hb,?_,hd,he⟩
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  have h₁₁ : (11:F) = 0 := by decide
  linear_combination hce + a^2*h₁₁

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
