module

public import Cyc22PaleyBandSixUpperRimEntry

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short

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

theorem even_joint (h : NonPaley M P a b c d A B f g) :
    Six (P ∪ short) 0 (A-1) 0 (B-A) 0 (-B) := by
  have he := joint h.cols h.apart h.col_poly
  simpa only [SignedSix,neg_zero,mul_zero] using he

theorem third_row (h : NonPaley M P a b c d A B f g) :
    f 3 7 = -b*f 0 4 ∧ f 3 5 = 2*b*A*f 0 4 := by
  obtain ⟨_,_,_,h₃,_,h₅⟩ := first (even_joint h) h.law
  constructor
  · have e := h.law.x.step 3 (by decide) 7 (by decide) (by decide)
    change 2*f 3 7 = 0*(5*f 2 6)-a*(10*f 1 5)-b*(2*f 0 4)-c*0-d*0 at e
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    rw [e,h₅]
    ring
  · have e := h.law.x.step 3 (by decide) 5 (by decide) (by decide)
    change 10*f 3 5 = 0*(2*f 2 4)-a*(6*f 1 3)-b*(2*f 0 2)-c*0-d*0 at e
    apply mul_left_cancel₀ (by decide : (10:F) ≠ 0)
    rw [e,h₃,h.start.terms.two]
    refine Reduce.eleven (-2*b*A*f 0 4) ?_
    ring

theorem skew_quadratic (h : NonPaley M P a b c d A B f g) (hb : b ≠ 0) :
    A = 4 := by
  obtain ⟨h₇,h₅⟩ := third_row h
  have e := (project (even_joint h) h.law 3 (by decide) (by decide)).c5
  simp only [r5,u7,u8,u9,h.law.x.far 3 9 (by decide),h₅,h₇,zero_mul,mul_zero,sub_zero] at e
  have ht : 3*A = 1 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hb h.start.lead)
    rw [mul_zero,← e]
    ring
  exact mul_left_cancel₀ (by decide : (3:F) ≠ 0) (ht.trans (by decide))

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
