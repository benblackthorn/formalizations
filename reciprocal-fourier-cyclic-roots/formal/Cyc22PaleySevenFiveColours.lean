module

public import Cyc22PaleySevenFiveCoefficientLaw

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

/-- False: eight distinct keys. True: the two layers share their
center. The same scale is negated on the odd layer. -/
@[expose] def red (b : Bool) (z l : F) : Keys :=
  if b then {z,z+l,z+2*l,z-3*l} else {z+2*l,z+5*l,z-4*l,z-3*l}

/-- Red column pattern evaluated at the opposite scale. -/
abbrev blue (b : Bool) (z l : F) : Keys := red b z (-l)

theorem four_bound (a b c d : F) : ({a,b,c,d} : Keys).card ≤ 4 := by
  have h₁ := Finset.card_insert_le a ({b,c,d} : Keys)
  have h₂ := Finset.card_insert_le b ({c,d} : Keys)
  have h₃ := Finset.card_insert_le c ({d} : Keys)
  rw [Finset.card_singleton] at h₃
  omega

theorem red_bound (b : Bool) (z l : F) : (red b z l).card ≤ 4 := by
  cases b <;> exact four_bound _ _ _ _

variable {a b c d e : F}

/-- The ordered linear term fixes the sign of the scale.
In particular there is no need for a square-root convention. -/
theorem Balanced.scale (h : Balanced a b c d e) :
    ∃ l : F, l ≠ 0 ∧ a = 6*l^2 ∧ b = -3*l^3 ∧ c = -l^4 := by
  have h₁₁ : (11:F) = 0 := by decide
  let l := -b / (6*a)
  have hd := mul_ne_zero (by decide : (6:F) ≠ 0) h.unit
  have hl : 6*a*l = -b := mul_div_cancel₀ _ hd
  have hs : l^2 = 2*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination (6*a*l-b)*hl + h.second - 7*a^3*h₁₁
  refine ⟨l,?_,?_,?_,?_⟩
  · intro he
    exact (mul_ne_zero (by decide : (2:F) ≠ 0) h.unit) (hs.symm.trans (by simp [he]))
  · linear_combination -6*hs - a*h₁₁
  · linear_combination hl + 3*l*hs
  linear_combination h.constant + (l^2+2*a)*hs

theorem red_factor (x l : F) :
    x^4+(6*l^2)*x^2+(-3*l^3)*x+ -l^4 =
      (x-2*l)*(x-5*l)*(x+4*l)*(x+3*l) := by
  have h₁₁ : (11:F) = 0 := by decide
  linear_combination (3*l^2*x^2+l^3*x-11*l^4)*h₁₁

theorem identify_red {P : Keys} (hp : P.card = 4) {z l : F}
    (h : ∀ x, x+z ∈ P → x^4+(6*l^2)*x^2+(-3*l^3)*x+ -l^4 = 0) :
    P = red false z l := by
  refine Finset.eq_of_subset_of_card_le ?_ ((red_bound false z l).trans hp.ge)
  intro y hy
  have he := h (y-z) (by rw [sub_add_cancel]; exact hy)
  rw [red_factor] at he
  simp only [mul_eq_zero] at he
  change y ∈ ({z+2*l,z+5*l,z-4*l,z-3*l} : Keys)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases he with ((he | he) | he) | he
  · exact Or.inl (by linear_combination he)
  · exact Or.inr (Or.inl (by linear_combination he))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination he)))
  exact Or.inr (Or.inr (Or.inr (by linear_combination he)))

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
