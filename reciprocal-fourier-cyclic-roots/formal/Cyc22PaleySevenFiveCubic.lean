module

public import Cyc22PaleySevenFiveDisjoint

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

open Polynomial

variable {P N : Keys} {r : F}

/-- The difference quotient of the actual high-degree Pascal
polynomial at the shared site. No division of functions is used. -/
abbrev slope (h : Contact P N) (r : F) : Polynomial F :=
  C (h.A.coeff 1+h.A.coeff 2*r+h.A.coeff 3*r^2+h.A.coeff 4*r^3) +
  C (h.A.coeff 2+h.A.coeff 3*r+h.A.coeff 4*r^2)*X^1 +
  C (h.A.coeff 3+h.A.coeff 4*r)*X^2 + C (h.A.coeff 4)*X^3

theorem slope_deg (h : Contact P N) (r : F) : (slope h r).natDegree < 4 := by
  suffices (slope h r).natDegree ≤ 3 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h₀ : i ≠ 0 := by omega
  have h₁ : i ≠ 1 := by omega
  have h₂ : i ≠ 2 := by omega
  have h₃ : i ≠ 3 := by omega
  simp only [slope,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,
    ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,mul_zero,add_zero]

theorem slope_eval (h : Contact P N) (r x : F) :
    (x-r)*(slope h r).eval x = h.A.eval x - h.A.eval r := by
  simp only [slope,eval_add,eval_mul,eval_C,eval_pow,eval_X,h.readA]
  ring

theorem common_face (h : Contact P N) (hr : r ∈ P) (hs : r ∈ N) :
    SixField.Face 4 (P.erase r) (N.erase r) := by
  have hn : h.B.coeff 1 ≠ 0 := by
    intro he
    have hz : h.B.eval r = 0 := by
      apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
      linear_combination h.plus _ hr - h.minus _ hs
    rw [h.readB,he,zero_mul,add_zero] at hz
    apply h.live
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ ?_ ?_
    · intro x _
      rw [h.readB,hz,he,zero_mul,add_zero]
    rw [Finset.card_univ,ZMod.card]
    have := h.low
    omega
  refine ⟨slope h r,slope_deg h r,-h.B.coeff 1,neg_ne_zero.mpr hn,?_,?_⟩
  · intro x hx
    obtain ⟨hnx,hx⟩ := Finset.mem_erase.mp hx
    apply mul_left_cancel₀ (sub_ne_zero.mpr hnx)
    rw [slope_eval]
    have hsx := h.plus x hx
    have hsr := h.plus r hr
    rw [h.readB] at hsx hsr
    linear_combination hsx - hsr
  intro x hx
  obtain ⟨hnx,hx⟩ := Finset.mem_erase.mp hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr hnx)
  rw [slope_eval,neg_neg]
  have hsx := h.minus x hx
  have hsr := h.minus r hs
  rw [h.readB] at hsx hsr
  linear_combination hsx - hsr

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
