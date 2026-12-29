module

public import Cyc22PaleyTripleGap
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem cubic_delta {a b c d l x y : F} (hn : x ≠ y)
    (hx : a*x^3+b*x^2+c*x+d = l) (hy : a*y^3+b*y^2+c*y+d = l) :
    a*(x^2+x*y+y^2)+b*(x+y)+c = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [mul_zero]
  calc
    _ = (a*x^3+b*x^2+c*x+d) - (a*y^3+b*y^2+c*y+d) := by ring
    _ = 0 := by rw [hx,hy,sub_self]

private theorem second_delta {a b c x y z : F} (hn : y ≠ z)
    (hy : a*(x^2+x*y+y^2)+b*(x+y)+c = 0)
    (hz : a*(x^2+x*z+z^2)+b*(x+z)+c = 0) : a*(x+y+z)+b = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [mul_zero]
  calc
    _ = (a*(x^2+x*y+y^2)+b*(x+y)+c) - (a*(x^2+x*z+z^2)+b*(x+z)+c) := by ring
    _ = 0 := by rw [hy,hz,sub_self]

theorem constant_on_four {P : Keys} (hp : P.card = 4) {a b c d l : F}
    (h : ∀ x ∈ P, a*x^3+b*x^2+c*x+d = l) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hp
  have hx := h x (by simp)
  have he := cubic_delta hxy hx (h y (by simp))
  have h₁ := second_delta hyz he (cubic_delta hxz hx (h z (by simp)))
  have h₂ := second_delta hyw he (cubic_delta hxw hx (h w (by simp)))
  have ha : a = 0 := by
    by_contra hn
    exact hzw (add_left_cancel (mul_left_cancel₀ hn
      (add_right_cancel (h₁.trans h₂.symm))))
  rw [ha,zero_mul,zero_add] at h₁
  rw [ha,h₁,zero_mul,zero_mul,zero_add,zero_add] at he
  exact ⟨ha,h₁,he⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
