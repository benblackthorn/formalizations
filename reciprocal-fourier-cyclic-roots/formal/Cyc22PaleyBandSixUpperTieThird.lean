module

public import Cyc22PaleyBandSixUpperTieCubic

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

theorem third_high (s : BalancedSigns P N A f) (t : FiveLaw P N m 0 b c d f g) :
    f 2 6 = 0 ∧ f 3 7 = 0 ∧ f 3 6 = b*f 0 3 := by
  obtain ⟨q,y,z,w,r⟩ := s.six
  have h₁ := (first r t).2.2.2.2.2
  have h₂ := second r t
  have h₆ : f 2 6 = 0 := by
    have e := t.x.step 2 (by decide) 6 (by decide) (by decide)
    change 5*f 2 6 = m*(10*f 1 5)-0*(2*f 0 4)-b*0-c*0-d*0 at e
    simp only [h₁,mul_zero,zero_mul,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by decide)
  have h₇ : f 3 7 = 0 := by
    have e := t.x.step 3 (by decide) 7 (by decide) (by decide)
    change 2*f 3 7 = m*(5*f 2 6)-0*(10*f 1 5)-b*(2*f 0 4)-c*0-d*0 at e
    simp only [h₆,s.high,mul_zero,zero_mul,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by decide)
  refine ⟨h₆,h₇,?_⟩
  have e := t.x.step 3 (by decide) 6 (by decide) (by decide)
  change 5*f 3 6 = m*(10*f 2 5)-0*(2*f 1 4)-b*(6*f 0 3)-c*0-d*0 at e
  simp only [h₂,mul_zero,zero_mul,sub_zero] at e
  apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
  rw [e]
  refine Reduce.eleven (-b*f 0 3) ?_
  ring

theorem third_correction (s : BalancedSigns P N A f) (t : FiveLaw P N m 0 b c d f g) :
    f 3 4 = 2*A*(b*f 0 3) := by
  obtain ⟨q,y,z,w,r⟩ := s.six
  obtain ⟨_,h₇,h₆⟩ := third_high s t
  have e := (project r t 3 (by decide) (by decide)).c4
  simp only [r4,u6,u7,u8,u9,t.x.far 3 8 (by decide),t.x.far 3 9 (by decide),
    h₇,h₆,mul_zero,sub_zero] at e
  exact sub_eq_zero.mp e

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
