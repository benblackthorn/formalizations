module

import Cyc22SixColumnSign
public import Cyc22ReverseFour

/-! Determine the squares algebraically in the reflected and non-reflected cases. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming choice → sq_cases

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem nonsquare {c : F} (hn : c ≠ 0) (hp : c^5 ≠ 1) (x : F) (he : x^2 = c) :
    False := by
  have hx : x ≠ 0 := by intro h; exact hn (by rw [← he,h]; simp)
  apply hp
  rw [← he,show (x^2)^5=x^10 by ring]
  exact ZMod.pow_card_sub_one_eq_one hx

variable {a r s : F}

theorem symmetric_case (ha : a^2 = 3 ∨ a^2 = 4 ∨ a^2 = 5 ∨ a^2 = 9)
    (he : 2*a^2+r^2+s^2 = 4) (h : r+s=0) :
    s = -r ∧ ((a^2=4 ∧ r^2=9) ∨ (a^2=9 ∧ r^2=4)) := by
  have hs : s = -r := eq_neg_of_add_eq_zero_left ((add_comm s r).trans h)
  rw [hs] at he
  have hr : r^2 = 2-a^2 := by
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    calc
      _ = 2*a^2+r^2+(-r)^2 - 2*a^2 := by ring
      _ = _ := by rw [he]; ring
  refine ⟨hs,?_⟩
  rcases ha with h₀ | h₀ | h₀ | h₀
  · rw [h₀] at hr
    exact (nonsquare (c := 2-3) (by decide) (by decide) r hr).elim
  · exact .inl ⟨h₀,by rw [hr,h₀]; decide⟩
  · rw [h₀] at hr
    exact (nonsquare (c := 2-5) (by decide) (by decide) r hr).elim
  exact .inr ⟨h₀,by rw [hr,h₀]; decide⟩

theorem asymmetric_case (ha : a^2 = 3 ∨ a^2 = 4 ∨ a^2 = 5 ∨ a^2 = 9)
    (he : 2*a^2+r^2+s^2 = 4) (h : r+s≠0) (hm : r^2-r*s+s^2-1=0) :
    a^2=3 ∧ r*s=8 ∧ ((r+s)=6 ∨ (r+s)= -6) := by
  have hp : r*s = 3-2*a^2 := by
    calc
      _ = (2*a^2+r^2+s^2) - (r^2-r*s+s^2-1) - 2*a^2 - 1 := by ring
      _ = _ := by rw [he,hm]; ring
  have hr : (r+s)^2 = 10-6*a^2 := by
    calc
      _ = 2*a^2+r^2+s^2 + 2*(r*s) - 2*a^2 := by ring
      _ = _ := by rw [he,hp]; ring
  have ha' : a^2 = 3 := by
    rcases ha with h₀ | h₀ | h₀ | h₀
    · exact h₀
    · rw [h₀] at hr
      exact (nonsquare (c := 10-6*4) (by decide) (by decide) (r+s) hr).elim
    · rw [h₀] at hr
      exact (nonsquare (c := 10-6*5) (by decide) (by decide) (r+s) hr).elim
    rw [h₀,show (10-6*9:F)=0 by decide] at hr
    exact (pow_ne_zero 2 h hr).elim
  exact ⟨ha',by rw [hp,ha']; decide,sq_cases (by rw [hr,ha']; decide)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
