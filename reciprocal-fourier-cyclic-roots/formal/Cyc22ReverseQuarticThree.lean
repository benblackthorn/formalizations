module

import Cyc22DigitsLabelCentralFlatFifth
public import Cyc22ReverseQuarticUnits
import Mathlib.Data.Finset.Card

/-! A quadratic constant at three distinct keys has no quadratic or linear term, in any centred
  chart. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_back

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem cancel_pair {x y m a b : F} (hne : x ≠ y)
    (h : a*(x-m)^2 + b*(x-m) = a*(y-m)^2 + b*(y-m)) :
    a*(x+y-2*m) + b = 0 := by
  have hc : (x-y) * (a*(x+y-2*m) + b) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hne)

theorem constant_three {S : Keys} (hs : S.card = 3) (m a b : F)
    (h : ∀ x ∈ S, ∀ y ∈ S, a*(x-m)^2 + b*(x-m) = a*(y-m)^2 + b*(y-m)) :
    a = 0 ∧ b = 0 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hs
  have e := cancel_pair hxy (h x (by simp) y (by simp))
  have f := cancel_pair hxz (h x (by simp) z (by simp))
  have g : a * (y-z) = 0 := by linear_combination e - f
  have ha := (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr hyz)
  exact ⟨ha, by simpa only [ha,zero_mul,zero_add] using e⟩

theorem cubic_parameter {S : Keys} {p : F} (hs : S.card = 3)
    (h : ∀ x ∈ S, ∀ y ∈ S, x^3 + 6*(-p/20)*x = y^3 + 6*(-p/20)*y) :
    p ≠ 0 := by
  intro hp
  obtain ⟨x,y,z,hxy,_,_,rfl⟩ := Finset.card_eq_three.mp hs
  have he : x^3 = y^3 := by
    simpa only [hp,neg_zero,zero_div,mul_zero,zero_mul,add_zero] using
      h x (by simp) y (by simp)
  exact hxy ((cube_back x).symm.trans ((congrArg (fun t : F => t^7) he).trans (cube_back y)))

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
