module

public import Cyc22PaleyBandSixUpperRimSkewPair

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

/-- Coefficients forced by reduction of T⁶. These low terms, not
only the shifted high terms, enter the fifth-grade obstruction. -/
theorem corrections_two (h : NonPaley M P a b c d 4 1 f g) :
    f 2 6 = 4*a*f 0 4 ∧ f 2 4 = 12*a*f 0 4 ∧ f 2 2 = 32*a*f 0 4 := by
  have h₆ := (order_two h.start h.law).2
  obtain ⟨_,_,h₂,_,h₄,_⟩ := project (even_joint h) h.law 2 (by decide) (by decide)
  simp only [r2,r4,u6,u7,u8,u9,h.law.x.far 2 8 (by decide),h.law.x.far 2 9 (by decide),
    h₆,zero_mul,mul_zero,sub_zero] at h₄ h₂
  refine ⟨h₆,?_,?_⟩
  · rw [sub_eq_zero.mp h₄]
    ring
  · rw [sub_eq_zero.mp h₂]
    refine Reduce.eleven (-4*a*f 0 4) ?_
    ring

/-- The third-order correction in degree three retains the sign. -/
theorem correction_three (h : NonPaley M P a b c d 4 1 f g) :
    f 3 3 = -8*b*f 0 4 := by
  have he := (project (even_joint h) h.law 3 (by decide) (by decide)).c3
  simp only [r3,u7,u8,u9,h.law.x.far 3 9 (by decide),(third_row h).1,
    zero_mul,mul_zero,sub_zero] at he
  rw [sub_eq_zero.mp he]
  refine Reduce.eleven (b*f 0 4) ?_
  ring

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
