module

public import Cyc22PaleyBandSixUpperPower

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

/-- Explicit degree-seven quotient candidate in the normalized quartic calculation. -/
abbrev quotientPart (b c x : F) :=
  x^7-x^5-b*x^4+(1-c)*x^3+2*b*x^2+(b^2+2*c-1)*x+2*b*c-3*b

/-- Constant coefficient test for the normalized quartic reduction. -/
abbrev c0 (b c : F) := b*c*(3-2*c)
/-- Linear coefficient test for the normalized quartic reduction. -/
abbrev c1 (b c : F) := 3*b^2-3*b^2*c-2*c^2+c-1
/-- Quadratic coefficient test for the normalized quartic reduction. -/
abbrev c2 (b c : F) := b*(4-6*c-b^2)
/-- Cubic coefficient test for the normalized quartic reduction. -/
abbrev c3 (b c : F) := c^2-3*c+1-3*b^2

theorem remainder (b c x : F) :
    x^11-x = quotientPart b c x*(x^4+x^2+b*x+c) +
      (c0 b c+c1 b c*x+c2 b c*x^2+c3 b c*x^3) := by
  simp only [quotientPart,c0,c1,c2,c3]
  ring

theorem centre_coeff {M : Keys} {b c : F} (hm : M.card = 4)
    (e : Quartic M 0 1 b c) :
    c0 b c = 0 ∧ c1 b c = 0 ∧ c2 b c = 0 ∧ c3 b c = 0 := by
  let w : ℕ → F := fun i => if i = 0 then c0 b c else if i = 1 then c1 b c
    else if i = 2 then c2 b c else c3 b c
  have p := recover hm w (by
    intro x hx
    have h : x^4+x^2+b*x+c = 0 := by rw [e x hx]; ring
    have hx' := remainder b c x
    rw [(show ∀ y : F, y^11 = y by decide) x,sub_self,h,mul_zero,zero_add] at hx'
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
    exact hx'.symm)
  exact ⟨p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide)⟩

/-- The quadratic coefficient and the vanishing cubic term already
determine which of two families remains. No enumeration of four-sets. -/
theorem centre_split {M : Keys} {b c : F} (hm : M.card = 4)
    (e : Quartic M 0 1 b c) :
    (b = 0 ∧ c = 9) ∨ (b ≠ 0 ∧ c = 0) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := centre_coeff hm e
  by_cases hb : b = 0
  · subst b
    left
    refine ⟨rfl,?_⟩
    apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    calc
      _ = 1-c1 0 c-2*c3 0 c := by rw [c1,c3]; ring
      _ = _ := by rw [h₁,h₃]; decide
  right
  refine ⟨hb,?_⟩
  by_contra hc
  have hd := (mul_eq_zero.mp h₀).resolve_left (mul_ne_zero hb hc)
  have h : c = 7 := by
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    exact (sub_eq_zero.mp hd).symm.trans (by decide)
  subst c
  have ht := (mul_eq_zero.mp h₂).resolve_left hb
  rw [c1,← sub_eq_zero.mp ht] at h₁
  exact (by decide : 3*(4-6*7)-3*(4-6*7)*7-2*(7:F)^2+7-1 ≠ 0) h₁

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
