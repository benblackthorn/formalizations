module

public import Cyc22DigitsLabelCentralFlatMoments
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C : Keys} {s t : F}

/-- Quadratic form given by the two squares and their product term. -/
abbrev triangle (u v : F) := u^2 + u*v + v^2

theorem Collision.fourth (h : Collision C s t) :
    triangle (offset s) (offset t) * (spread C + turn C) + (spread C - turn C) = 0 := by
  have k (a u v : F) : ray 4 u a - ray 4 v a = 8*(u-v)*
      (triangle u v * ((chargeAt a)^2 + chargeAt a*a) +
        ((chargeAt a)^2 - chargeAt a*a + chargeAt a)) := by
    unfold ray triangle chargeAt
    ring
  have he := h.constraint 4
  simp only [k,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib] at he
  have hg := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide : (8 : F) ≠ 0) h.gap)
  change triangle (offset s) (offset t) * (spread C + turn C) +
    (spread C - turn C + baseSum C) = 0 at hg
  rw [h.base,add_zero] at hg
  exact hg

theorem Collision.fifth (h : Collision C s t) :
    (offset s ^ 2 - offset t ^ 2) *
      ((offset s ^ 2 + offset t ^ 2) * thirdTurn C +
        2*(thirdTurn C - 2*(spread C + turn C) + turn C)) = 0 := by
  have k (a u v : F) : ray 5 u a - ray 5 v a = 10*(u^2-v^2)*
      ((u^2+v^2)*(chargeAt a*a^3) +
        2*(chargeAt a*a^3 - 2*((chargeAt a)^2 + chargeAt a*a) + chargeAt a*a)) := by
    unfold ray chargeAt
    ring
  have he := h.constraint 5
  simp only [k,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib] at he
  rw [mul_assoc] at he
  exact (mul_eq_zero.mp he).resolve_left (by decide : (10 : F) ≠ 0)

theorem Collision.opposite (h : Collision C s t) (ht : turn C ≠ 0) :
    offset t = -offset s :=
  eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h.turn_zero).resolve_right ht)

theorem Collision.radius (h : Collision C s t) (ht : turn C ≠ 0) :
    offset s ^ 2 * (spread C + turn C) = turn C - spread C := by
  have hf := h.fourth
  rw [h.opposite ht,show triangle (offset s) (-offset s) = offset s ^ 2 by
    unfold triangle; ring] at hf
  exact (eq_neg_of_add_eq_zero_left hf).trans (neg_sub _ _)

theorem Collision.radius_unit (h : Collision C s t) (ht : turn C ≠ 0) :
    spread C + turn C ≠ 0 := by
  intro he
  have hm := h.radius ht
  rw [he,mul_zero] at hm
  rw [← sub_eq_zero.mp hm.symm,← two_mul] at he
  exact mul_ne_zero (by decide : (2 : F) ≠ 0) ht he

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
