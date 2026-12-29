module

public import Mathlib.Data.Int.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/- Squared norm of six unsigned counts in the basis 1,w, with w²=w−1. -/
namespace BHP9.Hexagon

/-- Squared hexagonal norm of the six counts evaluated at a primitive sixth root. -/
@[expose] def score (a b c d e f : ℤ) : ℤ :=
  (a-c-d+f)^2 + (a-c-d+f)*(b+c-e-f) + (b+c-e-f)^2

variable {a b c d e f : ℤ}

theorem turn (a b c d e f : ℤ) : score b c d e f a = score a b c d e f := by
  unfold score
  ring

theorem upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    score a b c d e f ≤ (a+b+c+d+e+f)^2 := by
  rw [← sub_nonneg, show (a+b+c+d+e+f)^2 - score a b c d e f =
    a*b + b*c + c*d + d*e + e*f + f*a +
    3*(a*c + b*d + c*e + d*f + e*a + f*b) + 4*(a*d + b*e + c*f) by
      unfold score
      ring]
  positivity

private theorem lower (a b c d e f : ℤ) : 0 ≤ score a b c d e f := by
  have h : 0 ≤ 2 * score a b c d e f := by
    rw [← show (a-c-d+f)^2 + (b+c-e-f)^2 + (a-c-d+f+(b+c-e-f))^2 =
      2 * score a b c d e f by unfold score; ring]
    positivity
  omega

/- A complete triangle, two copies of two non-neighbouring bins, or
two copies of opposite bins each preclude a strictly high edge. -/
theorem excluded (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (total : a+b+c+d+e+f=6) (high : 16 < score a b c d e f) :
    (1 ≤ a → 1 ≤ c → 1 ≤ e → False) ∧
    (2 ≤ a → 2 ≤ c → False) ∧ (2 ≤ a → 2 ≤ d → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    have h := upper (sub_nonneg.mpr x) hb (sub_nonneg.mpr y) hd (sub_nonneg.mpr z) hf
    rw [show a-1+b+(c-1)+d+(e-1)+f = 3 by omega,
      show score (a-1) b (c-1) d (e-1) f = score a b c d e f by unfold score; ring,
        show (3 : ℤ)^2 = 9 by decide] at h
    omega
  · intro x y
    have h := upper (sub_nonneg.mpr x) hb (sub_nonneg.mpr y) hd he hf
    rw [show a-2+b+(c-2)+d+e+f = 2 by omega, show (2 : ℤ)^2 = 4 by decide] at h
    have eq : 2 * score (a-2) b (c-2) d e f + 8 =
        score a b c d e f + score (a-4) b (c-4) d e f := by unfold score; ring
    have h' := lower (a-4) b (c-4) d e f
    omega
  · intro x y
    have h := upper (sub_nonneg.mpr x) hb hc (sub_nonneg.mpr y) he hf
    rw [show a-2+b+c+(d-2)+e+f = 2 by omega,
      show score (a-2) b c (d-2) e f = score a b c d e f by unfold score; ring,
        show (2 : ℤ)^2 = 4 by decide] at h
    omega

end BHP9.Hexagon
