module

public import Cyc22PaleyBandSixUpperRimQuintic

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

variable {M P : Keys} {a b c d A B : F} {f g : Tape}

theorem scale_of (ha : a ≠ 0) (hb : b ≠ 0) (hc : c = 7*a^2) (h : b^2 = 6*a^3) :
    ∃ l : F, l ≠ 0 ∧ a = 8*l^2 ∧ b = 5*l^3 ∧ c = 8*l^4 := by
  let l := 6*b/a
  have e : l*a = 6*b := div_mul_cancel₀ _ ha
  have eq : l^2 = 7*a := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [← mul_pow,e,mul_pow,h]
    refine Reduce.eleven (19*a^3) ?_
    ring
  refine ⟨l,div_ne_zero (mul_ne_zero (by decide) hb) ha,?_,?_,?_⟩
  · rw [eq]
    refine Reduce.eleven (-5*a) ?_
    ring
  · calc
      _ = 5*(l*(7*a)) := by
        rw [show l*(7*a) = 7*(l*a) by ring,e]
        refine Reduce.eleven (-19*b) ?_
        ring
      _ = 5*l^3 := by rw [← eq]; ring
  · rw [hc,show l^4 = (l^2)^2 by ring,eq]
    refine Reduce.eleven (-35*a^2) ?_
    ring

/-- Two physical alternatives, with the same column polarity and
singleton throughout. The second case has the actual skew scale. -/
theorem choices (h : NonPaley M P a b c d A B f g) :
    Quintic M 0 a 0 c 0 ∨
    (P = Skew.poles ∧ ∃ l : F, l ≠ 0 ∧ Quintic M 0 (8*l^2) (5*l^3) (8*l^4) 0) := by
  by_cases hb : b = 0
  · subst b
    have hd := reflection_origin a c d h.rows h.nonzero h.row_poly
    subst d
    exact .inl h.row_poly
  · have hu := skew_quadratic h hb
    subst A
    have hv := skew_constant h.cols h.col_poly
    subst B
    have hd := skew_origin h
    subst d
    obtain ⟨hc,he⟩ := skew_coeffs a b c h.rows h.nonzero hb h.row_poly
    obtain ⟨l,hl,h₁,h₂,h₃⟩ := scale_of h.nonzero hb hc he
    refine .inr ⟨skew_poles h,l,hl,?_⟩
    rw [← h₁,← h₂,← h₃]
    exact h.row_poly

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
