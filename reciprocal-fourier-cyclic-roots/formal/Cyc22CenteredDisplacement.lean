module

public import Cyc22CenteredBalanced

/-! Balanced jet coordinates: no mask or Fourier tests enter this scalar implication. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

/-- Coordinates in the order t, r, d, c, E, J, e₂(X), e₃(X), e₄(X), A, B, D. -/
structure Jet where
  /-- Cubic coefficient of the column quartic. -/
  t : F
  /-- Root of the linear correction to the column quartic. -/
  r : F
  /-- Translation of the column argument. -/
  d : F
  /-- Slope of the signed linear correction to the column quartic. -/
  c : F
  /-- Linear coefficient of the odd row cubic. -/
  E : F
  /-- Negative constant term of the odd row cubic. -/
  J : F
  /-- Fourth-degree coefficient of the even row sextic. -/
  u : F
  /-- Negative cubic coefficient of the even row sextic. -/
  v : F
  /-- Quadratic coefficient of the even row sextic. -/
  w : F
  /-- Negative linear coefficient of the even row sextic. -/
  A : F
  /-- Constant coefficient of the even row sextic. -/
  B : F
  /-- Auxiliary field parameter of the centred polynomial chart. -/
  D : F

/-- The fifth reversed coefficient, the avoided root, and the two second-order equations. -/
structure Lower (j : Jet) : Prop where
  fifth : j.t * ((j.t ^ 2 + 2) * (j.t ^ 2 + 3)) = 0
  avoided : j.r ≠ 0 → (j.r - j.t) ^ 2 = 1
  centered : j.d = -2 * j.t
  active : j.E ≠ 0
  top : 12 * j.u = 42 * j.E
  secondLow : 30 * (j.r - j.t) * j.E = -12 * j.t * j.u
  phase : j.c ^ 2 =
    2 * (j.t ^ 2 + 6) * (j.t ^ 4 + 3 * j.t ^ 2 - 1) + (j.t ^ 3 + 7 * j.t) ^ 2 -
      (7 * j.t ^ 6 + 35 * j.t ^ 4 + 21 * j.t ^ 2 + 1)
  sign : j.c ≠ 3

theorem row_second {j : Jet} (h : Lower j) : j.u = -2 * j.E := by
  have e := h.top
  rw [show (12 : F) = 1 by decide, one_mul, show (42 : F) = -2 by decide] at e
  exact e

theorem displaced {j : Jet} (h : Lower j) : j.r = 4 * j.t := by
  have e := h.secondLow
  rw [row_second h] at e
  have v : 30 * j.r * j.E = 54 * j.t * j.E := by linear_combination e
  have a := mul_right_cancel₀ h.active v
  apply mul_left_cancel₀ (show (30 : F) ≠ 0 by decide)
  rw [a, ← mul_assoc, show (30 : F) * 4 = 54 by decide]

/-- The linear root cannot be an ordinary singleton. This bypasses a separate table. -/
theorem double_midpoint {j : Jet} (h : Lower j) : j.t = 0 := by
  by_contra ht
  have hr : j.r ≠ 0 := by
    rw [displaced h]
    exact mul_ne_zero (show (4 : F) ≠ 0 by decide) ht
  have e := h.avoided hr
  rw [displaced h] at e
  have f : 9 * j.t ^ 2 = 1 := by linear_combination e
  have z := (mul_eq_zero.mp h.fifth).resolve_left ht
  rcases mul_eq_zero.mp z with ha | hb
  · have ha' : j.t ^ 2 = -2 := by linear_combination ha
    rw [ha'] at f
    exact (show (9 : F) * -2 ≠ 1 by decide) f
  · have hb' : j.t ^ 2 = -3 := by linear_combination hb
    rw [hb'] at f
    exact (show (9 : F) * -3 ≠ 1 by decide) f

theorem column_values {j : Jet} (h : Lower j) :
    j.t = 0 ∧ j.r = 0 ∧ j.d = 0 ∧ j.c = -3 := by
  have ht := double_midpoint h
  have hc : j.c ^ 2 = 9 := by rw [h.phase, ht]; decide
  have hz : (j.c - 3) * (j.c + 3) = 0 := by linear_combination hc
  have hp := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.sign)
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [displaced h, ht, mul_zero]
  · rw [h.centered, ht, mul_zero]
  · linear_combination hp

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
