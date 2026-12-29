module

public import Cyc22ReverseQuarticHorner
import Mathlib.FieldTheory.Finite.Basic

/-! Replace the monic term by t. No value of either quartic constant enters as a premise. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem coefficients {a b f g u v : F}
    (h : ∀ t : F, (t^4+a*t^2+b*t+f)*(t^4+a*t^2+b*t+g)*(t^3+u*t+v) = 0) :
    2*a+u = 0 ∧ 2*b+v = 0 ∧ a^2+(f+g)+2*a*u = 0 ∧
      2*a*b+2*b*u+2*a*v = 0 ∧ b^2+a*(f+g)+(a^2+(f+g))*u+2*b*v = 0 := by
  refine vanishing_top
    (f*g*v)
    (1 + f*g*u + b*(f+g)*v)
    (b*(f+g)*u + (b^2+a*(f+g))*v)
    (f*g + (b^2+a*(f+g))*u + 2*a*b*v)
    (b*(f+g) + 2*a*b*u + (a^2+(f+g))*v)
    _ _ _ _ _ ?_
  intro t
  have h₁₁ : t^11 = t := ZMod.pow_card t
  linear_combination h t - h₁₁

theorem cubic_collapses {a b f g u v : F}
    (h : ∀ t : F, (t^4+a*t^2+b*t+f)*(t^4+a*t^2+b*t+g)*(t^3+u*t+v) = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨h₉,h₈,h₇,h₆,h₅⟩ := coefficients h
  have hs : f+g = 3*a^2 := by linear_combination h₇ - (2*a)*h₉
  have hp : 6*(a*b) = 0 := by linear_combination (2*b)*h₉ + (2*a)*h₈ - h₆
  rw [hs] at h₅
  have hz : 3*b^2 + 5*a^3 = 0 := by linear_combination (4*a^2)*h₉ + (2*b)*h₈ - h₅
  have hab : a = 0 ∧ b = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ne6) with ha|hb
    · refine ⟨ha,?_⟩
      rw [ha,zero_pow (by decide : 3 ≠ (0 : ℕ)),mul_zero,add_zero] at hz
      by_contra hn
      exact mul_ne_zero ne3 (pow_ne_zero 2 hn) hz
    · refine ⟨?_,hb⟩
      rw [hb,zero_pow (by decide : 2 ≠ (0 : ℕ)),mul_zero,zero_add] at hz
      by_contra hn
      exact mul_ne_zero ne5 (pow_ne_zero 3 hn) hz
  rw [hab.1,mul_zero,zero_add] at h₉
  rw [hab.2,mul_zero,zero_add] at h₈
  exact ⟨h₉,h₈⟩

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
