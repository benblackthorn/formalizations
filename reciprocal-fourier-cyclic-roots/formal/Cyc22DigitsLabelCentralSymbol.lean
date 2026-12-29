module

public import Cyc22DigitsLabelCentralShapes
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {x y : F}

/-- Quadratic sign modulo eleven, with zero assigned to zero. -/
@[expose] def sign (x : F) : ℂ := if x = 0 then 0 else if x^5 = 1 then 1 else -1

theorem sign_zero : sign 0 = 0 := ite_eq_left rfl

theorem marks (hx : x ≠ 0) :
    (x^5 = 1 ∧ sign x = 1) ∨ (x^5 = -1 ∧ sign x = -1) := by
  have h : (x^5-1)*(x^5+1) = 0 := by
    have hf : x^10 = 1 := ZMod.pow_card_sub_one_eq_one hx
    rw [show (x^5-1)*(x^5+1) = x^10-1 by ring,hf,sub_self]
  by_cases h₁ : x^5 = 1
  · exact .inl ⟨h₁,by rw [sign,ite_eq_right hx,ite_eq_left h₁]⟩
  · have hm := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
    exact .inr ⟨eq_neg_of_add_eq_zero_left hm,by rw [sign,ite_eq_right hx,ite_eq_right h₁]⟩

theorem alternatives (hx : x ≠ 0) : sign x = 1 ∨ sign x = -1 :=
  (marks hx).imp And.right And.right

theorem sign_ne (hx : x ≠ 0) : sign x ≠ 0 := by
  rcases alternatives hx with h|h <;> rw [h] <;> simp

theorem sign_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    sign x = sign y ↔ x^5 = y^5 := by
  have hF : (1 : F) ≠ -1 := by decide
  have hC : (1 : ℂ) ≠ -1 := by norm_num
  rcases marks hx with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases marks hy with ⟨c,d⟩|⟨c,d⟩ <;> simp [a,b,c,d,hF,hF.symm,hC,hC.symm]

theorem sign_mul (x y : F) : sign (x*y) = sign x * sign y := by
  by_cases hx : x = 0
  · rw [hx,zero_mul,sign_zero,zero_mul]
  by_cases hy : y = 0
  · rw [hy,mul_zero,sign_zero,mul_zero]
  conv_lhs => rw [sign,ite_eq_right (mul_ne_zero hx hy),mul_pow]
  have hF : (-1 : F) ≠ 1 := by decide
  rcases marks hx with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases marks hy with ⟨c,d⟩|⟨c,d⟩ <;> simp [a,b,c,d,hF]

theorem sign_neg (x : F) : sign (-x) = -sign x := by
  have h₀ : (-1 : F) ≠ 0 := by decide
  have h₁ : (-1 : F)^5 ≠ 1 := by decide
  have hn : sign (-1) = -1 := by rw [sign,ite_eq_right h₀,ite_eq_right h₁]
  rw [← neg_one_mul x,sign_mul,hn,neg_one_mul]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
