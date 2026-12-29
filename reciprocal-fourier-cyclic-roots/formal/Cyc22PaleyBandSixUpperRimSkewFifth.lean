module

public import Cyc22PaleyBandSixUpperRimCorrection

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

/-- Raw equations after preserving the factorial multipliers at
degrees five and seven. -/
theorem fifth_terms (h : NonPaley M P a b c d 4 1 f g) :
    10*f 5 5 = (-16*a*b-9*d)*f 0 4 ∧ 2*f 5 7 = (-104*a*b-8*d)*f 0 4 ∧
    f 5 9 = (-18*a*b-2*d)*f 0 4 := by
  obtain ⟨_,p₁,_,p₃,_,p₅⟩ := first (even_joint h) h.law
  obtain ⟨u₆,u₄,u₂⟩ := corrections_two h
  obtain ⟨v₇,v₅⟩ := third_row h
  obtain ⟨c₀,c₂⟩ := skew_constants h
  refine ⟨?_,?_,?_⟩
  · have e := h.law.x.step 5 (by decide) 5 (by decide) (by decide)
    change 10*f 5 5 = 0*(2*f 4 4)-a*(6*f 3 3)-b*(2*f 2 2)-c*(1*f 1 1)-d*(1*f 0 0) at e
    rw [e,correction_three h,u₂,p₁,c₀]
    ring
  · have e := h.law.x.step 5 (by decide) 7 (by decide) (by decide)
    change 2*f 5 7 = 0*(5*f 4 6)-a*(10*f 3 5)-b*(2*f 2 4)-c*(6*f 1 3)-d*(2*f 0 2) at e
    rw [e,v₅,u₄,p₃,c₂]
    ring
  · have e := h.law.x.step 5 (by decide) 9 (by decide) (by decide)
    change 1*f 5 9 = 0*(5*f 4 8)-a*(2*f 3 7)-b*(5*f 2 6)-c*(10*f 1 5)-d*(2*f 0 4) at e
    rw [one_mul] at e
    rw [e,v₇,u₆,p₅]
    ring

theorem skew_origin (h : NonPaley M P a b c d 4 1 f g) : d = 0 := by
  obtain ⟨h₅,h₇,h₉⟩ := fifth_terms h
  have he := (project (even_joint h) h.law 5 (by decide) (by decide)).c5
  have e : (1364*a*b+91*d)*f 0 4 = 0 := by
    calc
      _ = 10*f 5 5 - 15*(2*f 5 7) + 10*f 5 9 := by rw [h₅,h₇,h₉]; ring
      _ = 10*r5 0 (4-1) 0 (1-4) f 5 := by
        rw [r5,u7,u9]
        refine Reduce.eleven (-10*f 5 9) ?_
        ring
      _ = 0 := by rw [he,mul_zero]
  apply mul_left_cancel₀ (by decide : (3:F) ≠ 0)
  rw [mul_zero,← (mul_eq_zero.mp e).resolve_right h.start.lead]
  refine Reduce.eleven (-124*a*b-8*d) ?_
  ring

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
