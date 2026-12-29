module

public import Cyc22PaleyBandSixUpperTieThird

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

namespace Tied

variable {P N : Keys} {A m b c d : F} {f g : Tape}

theorem fourth_high (s : BalancedSigns P N A f) (t : FiveLaw P N m 0 b c d f g) :
    f 4 8 = 0 ∧ f 4 7 = -3*(m*b+c)*f 0 3 ∧ f 4 5 = 9*m*f 3 4+c*f 0 1 := by
  obtain ⟨q,y,z,w,r⟩ := s.six
  obtain ⟨_,_,p,_,v,u⟩ := first r t
  obtain ⟨_,h₇,h₆⟩ := third_high s t
  refine ⟨?_,?_,?_⟩
  · have e := t.x.step 4 (by decide) 8 (by decide) (by decide)
    change 5*f 4 8 = m*(2*f 3 7)-0*(5*f 2 6)-b*(10*f 1 5)-c*(2*f 0 4)-d*0 at e
    simp only [h₇,u,s.high,mul_zero,zero_mul,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by decide)
  · have e := t.x.step 4 (by decide) 7 (by decide) (by decide)
    change 2*f 4 7 = m*(5*f 3 6)-0*(10*f 2 5)-b*(2*f 1 4)-c*(6*f 0 3)-d*0 at e
    simp only [h₆,v,mul_zero,zero_mul,sub_zero] at e
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    rw [e]
    refine Reduce.eleven (m*b*f 0 3) ?_
    ring
  · have e := t.x.step 4 (by decide) 5 (by decide) (by decide)
    change 10*f 4 5 = m*(2*f 3 4)-0*(6*f 2 3)-b*(2*f 1 2)-c*(1*f 0 1)-d*0 at e
    simp only [p,mul_zero,zero_mul,sub_zero] at e
    apply mul_left_cancel₀ (by decide : (10:F) ≠ 0)
    rw [e]
    refine Reduce.eleven (-8*m*f 3 4-c*f 0 1) ?_
    ring

/-- The corrected third-order term must enter the next obstruction. -/
theorem calibrated_fourth (s : BalancedSigns P N A f) (t : FiveLaw P N m 0 b c d f g) :
    c = 6*m*b := by
  obtain ⟨q,y,z,w,r⟩ := s.six
  obtain ⟨h₈,h₇,h₅⟩ := fourth_high s t
  have e := (project r t 4 (by decide) (by decide)).c5
  simp only [r5,u7,u8,u9,t.x.far 4 9 (by decide),h₈,h₇,h₅,s.low,
    third_correction s t,zero_mul,mul_zero,sub_zero] at e
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by decide : (7:F) ≠ 0) s.unit) s.live)
  rw [mul_zero,← e]
  refine Reduce.eleven (-6*A*f 0 3*m*b) ?_
  ring

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
