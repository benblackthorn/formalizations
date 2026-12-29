module

public import Cyc22PaleySevenFourBalance
public import Cyc22PaleySevenFourForm2
public import Cyc22PaleySevenFourForm4

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

namespace Six

variable (r : Six)

theorem two_four {q : C22ProjectiveRoot} (h : Hits q r) :
    r.power 2 = r.power 1^2 ∧ r.power 4 = r.power 1*r.power 3 := by
  have hj := r.price_jet h (.inl (rfl : (2:ℕ) = 2))
  have hk := r.price_jet h (.inr (rfl : (4:ℕ) = 4))
  rw [signed_2] at hj
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left
    (show (112 : F) ≠ 0 by decide))
  rw [signed_4,h₂,show (448 : F) = 8 by decide] at hk
  refine ⟨h₂,?_⟩
  apply mul_left_cancel₀ (show (8:F) ≠ 0 by decide)
  have char440 : (440 : F) = 0 := by decide
  linear_combination -hk - r.power 1^4*char440

variable (t s : F)

theorem shift₁ : (r.shift t s).power 1 = t*(r.power 1-6*s) := by
  simp only [shift,map,power,Five.map,Five.power]
  ring

theorem shift₂ : (r.shift t s).power 2 = t^2*(r.power 2-2*s*r.power 1+6*s^2) := by
  simp only [shift,map,power,Five.map,Five.power]
  ring

theorem shift₃ : (r.shift t s).power 3 =
    t^3*(r.power 3-3*s*r.power 2+3*s^2*r.power 1-6*s^3) := by
  simp only [shift,map,power,Five.map,Five.power]
  ring

theorem shift₄ : (r.shift t s).power 4 =
    t^4*(r.power 4-4*s*r.power 3+6*s^2*r.power 2-4*s^3*r.power 1+6*s^4) := by
  simp only [shift,map,power,Five.map,Five.power]
  ring

theorem equation₂ {q : C22ProjectiveRoot} (ht : t ≠ 0) (h : Hits q (r.shift t s)) :
    r.power 2-2*s*r.power 1+6*s^2 = (r.power 1-6*s)^2 := by
  have he := ((r.shift t s).two_four h).1
  rw [shift₂,shift₁,mul_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 ht) he

theorem equation₄ {q : C22ProjectiveRoot} (ht : t ≠ 0) (h : Hits q (r.shift t s))
    (h₁ : r.power 1 = 0) (h₂ : r.power 2 = 8) :
    r.power 4+2*s*r.power 3-96*s^2-30*s^4 = 0 := by
  have he := ((r.shift t s).two_four h).2
  rw [shift₄,shift₁,shift₃,h₁,h₂] at he
  apply mul_left_cancel₀ (pow_ne_zero 4 ht)
  linear_combination he

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
