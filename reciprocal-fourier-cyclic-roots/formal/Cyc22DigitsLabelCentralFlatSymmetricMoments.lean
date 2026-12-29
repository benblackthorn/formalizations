module

import Cyc22SixColumnSign
public import Cyc22DigitsLabelCentralFlatClearJoin

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → square_split

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (marks)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem symmetric_values :
    turn symmetricFour = 0 ∧ spread symmetricFour = 5 ∧ thirdTurn symmetricFour = 2 := by
  have hf := charges_four (a := 2) (b := 5) (c := 7) (d := 10)
    (by decide) (by decide) (by decide)
  simp only [turn,spread,thirdTurn,symmetricFour,hf]
  decide

variable {s t : F}

theorem symmetric_triangle (h : Collision symmetricFour s t) :
    triangle (offset s) (offset t) = -1 := by
  obtain ⟨h₁,h₂,_⟩ := symmetric_values
  have he := h.fourth
  rw [h₁,h₂,add_zero,sub_zero] at he
  apply mul_right_cancel₀ (by decide : (5 : F) ≠ 0)
  rw [eq_neg_of_add_eq_zero_left he,neg_one_mul]

theorem symmetric_difference (h : Collision symmetricFour s t) :
    offset s ^ 2 - offset t ^ 2 ≠ 0 := by
  intro hz
  rcases square_split (sub_eq_zero.mp hz) with e|e
  · exact h.apart (offset_inj e)
  have h₀ := symmetric_triangle h
  rw [e,show triangle (-offset t) (offset t) = offset t ^ 2 by unfold triangle; ring] at h₀
  have ht : offset t ≠ 0 := by
    intro he
    rw [he] at h₀
    exact (by decide : (0 : F)^2 ≠ -1) h₀
  have hf : (offset t ^ 2)^5 = 1 := by
    rw [show (offset t ^ 2)^5 = (offset t ^ 5)^2 by ring]
    rcases marks ht with a|a <;> rw [a.1] <;> decide
  rw [h₀] at hf
  exact (by decide : (-1 : F)^5 ≠ 1) hf

theorem symmetric_sum_squares (h : Collision symmetricFour s t) :
    offset s ^ 2 + offset t ^ 2 = 8 := by
  have hm := (mul_eq_zero.mp h.fifth).resolve_left (symmetric_difference h)
  obtain ⟨h₁,h₂,h₃⟩ := symmetric_values
  rw [h₁,h₂,h₃] at hm
  apply mul_right_cancel₀ (by decide : (2 : F) ≠ 0)
  rw [eq_neg_of_add_eq_zero_left hm]
  decide

theorem symmetric_product (h : Collision symmetricFour s t) :
    offset s * offset t = 2 := by
  have hm := symmetric_triangle h
  rw [triangle,add_right_comm,symmetric_sum_squares h] at hm
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hm)).trans (by decide)

theorem symmetric_sum (h : Collision symmetricFour s t) :
    offset s + offset t = 1 ∨ offset s + offset t = -1 := by
  apply square_split
  rw [show (offset s+offset t)^2 =
    (offset s^2+offset t^2) + 2*(offset s*offset t) by ring,
    symmetric_sum_squares h,symmetric_product h]
  decide

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
