module

public import Cyc22PaleyBandSevenSingleCoform
public import Cyc22PaleyBandSixUpperRimSkewFifth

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

namespace Rim

open Tied

variable (a b c d : F)

/-- Constant coefficient of the rim sextic cofactor. -/
abbrev part₀ := -a^3+2*a*c+b^2
/-- Linear coefficient of the rim sextic cofactor. -/
abbrev part₁ := 2*a*b-d
open BandSeven.Single.Factor renaming d → part₂
/-- Degree-six cofactor determined by the four quintic coefficients. -/
abbrev cofactor (x : F) :=
  x^6-a*x^4-b*x^3+part₂ a c*x^2+part₁ a b d*x+part₀ a b c

/-- Signed lower remainder, i.e. product minus X¹¹ plus X. -/
theorem row_cut {M : Keys} (hm : M.card = 5) (h : Quintic M 0 a b c d) :
    -a^4+3*a^2*c+3*a*b^2-c^2-2*b*d = 0 ∧ 3*a^2*b-2*b*c-2*a*d = 0 := by
  have e := quartic_cut hm (d*part₀ a b c) (c*part₀ a b c+d*part₁ a b d+1)
    (b*part₀ a b c+c*part₁ a b d+d*part₂ a c)
    (-a^4+3*a^2*c+3*a*b^2-c^2-2*b*d) (3*a^2*b-2*b*c-2*a*d) (by
      intro x hx
      have h₀ : x^5+a*x^3+b*x^2+c*x+d = 0 := by rw [h x hx]; ring
      calc
        _ = (x^5+a*x^3+b*x^2+c*x+d)*cofactor a b c d x-x^11+x := by
          simp only [cofactor,part₂,part₁,part₀]
          ring
        _ = 0 := by rw [h₀,(show ∀ t : F, t^11 = t by decide) x]; ring)
  exact e.2.2.2

theorem reflection_origin {M : Keys} (hm : M.card = 5) (ha : a ≠ 0)
    (h : Quintic M 0 a 0 c d) : d = 0 := by
  have e := (row_cut a 0 c d hm h).2
  simp only [mul_zero,zero_mul,sub_zero,zero_sub,neg_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by decide) ha)

theorem skew_coeffs {M : Keys} (hm : M.card = 5) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Quintic M 0 a b c 0) : c = 7*a^2 ∧ b^2 = 6*a^3 := by
  obtain ⟨u,v⟩ := row_cut a b c 0 hm h
  have hc : c = 7*a^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:F) ≠ 0) hb)
    calc
      _ = 2*b*(7*a^2)-(3*a^2*b-2*b*c-2*a*0) := by
        refine Reduce.eleven (-b*a^2) ?_
        ring
      _ = _ := by rw [v,sub_zero]
  refine ⟨hc,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:F) ≠ 0) ha)
  rw [hc] at u
  calc
    _ = 3*a*(6*a^3)+(-a^4+3*a^2*(7*a^2)+3*a*b^2-(7*a^2)^2-2*b*0) := by
      refine Reduce.eleven (a^4) ?_
      ring
    _ = _ := by rw [u,add_zero]

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
