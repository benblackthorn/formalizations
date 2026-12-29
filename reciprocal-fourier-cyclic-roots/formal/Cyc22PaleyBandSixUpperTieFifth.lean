module

public import Cyc22PaleyBandSixUpperTieHead
public import Cyc22PaleyBandSixUpperTape

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_ne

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

variable {P N : Keys} {p q y z w d : F} {f g : Tape}

theorem fifth_row (t : FiveLaw P N 0 0 0 0 d f g) :
    f 5 5 = d*f 0 0 ∧ f 5 6 = 2*d*f 0 1 ∧ f 5 7 = -d*f 0 2 ∧
    f 5 8 = d*f 0 3 ∧ f 5 9 = -2*d*f 0 4 := by
  have step (n : ℕ) (h : 5 ≤ n) (e : n < 10) :
      (n.factorial : F)*f 5 n = -(d*(((n-5).factorial:F)*f 0 (n-5))) := by
    rw [t.x.step 5 (by decide) n h e]
    simp only [zero_mul,sub_zero,zero_sub]; rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rw [step 5 (by decide) (by decide)]
    change -(d*(1*f 0 0)) = (10:F)*(d*f 0 0)
    refine Reduce.eleven (-d*f 0 0) ?_
    ring
  · apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rw [step 6 (by decide) (by decide)]
    change -(d*(1*f 0 1)) = (5:F)*(2*d*f 0 1)
    refine Reduce.eleven (-d*f 0 1) ?_
    ring
  · apply mul_left_cancel₀ (factorial_ne (k := 7) (by decide))
    rewrite [step 7 (by decide) (by decide)]
    change -(d*(2*f 0 2)) = (2:F)*(-d*f 0 2)
    ring
  · apply mul_left_cancel₀ (factorial_ne (k := 8) (by decide))
    rw [step 8 (by decide) (by decide)]
    change -(d*(6*f 0 3)) = (5:F)*(d*f 0 3)
    refine Reduce.eleven (-d*f 0 3) ?_
    ring
  · apply mul_left_cancel₀ (factorial_ne (k := 9) (by decide))
    rewrite [step 9 (by decide) (by decide)]
    change -(d*(2*f 0 4)) = (1:F)*(-2*d*f 0 4)
    ring

theorem fifth (s : Six (P ∪ N) 0 p q y z w) (t : FiveLaw P N 0 0 0 0 d f g)
    (hd : d ≠ 0) :
    f 0 0+p*f 0 2-q*f 0 3-2*(p^2-y)*f 0 4 = 0 := by
  obtain ⟨h₅,_,h₇,h₈,h₉⟩ := fifth_row t
  have e := (project s t 5 (by decide) (by decide)).c5
  simp only [r5,u7,u8,u9,h₅,h₇,h₈,h₉,zero_mul,sub_zero] at e
  apply mul_left_cancel₀ hd
  rw [mul_zero,← e]
  ring

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
