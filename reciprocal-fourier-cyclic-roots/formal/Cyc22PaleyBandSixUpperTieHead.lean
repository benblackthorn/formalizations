module

public import Cyc22PaleyBandSixUpperTieLow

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

variable {P N : Keys} {r p q y z w m a b c d : F} {f g : Tape}

/-- The fourth coefficient is nonzero only on a centred row polynomial. -/
theorem top_centre (s : Six (P ∪ N) r p q y z w) (t : FiveLaw P N m a b c d f g)
    (h : f 0 4 ≠ 0) : m = 0 := by
  have h₅ := (first s t).2.2.2.2.2
  have e := t.x.step 1 (by decide) 5 (by decide) (by decide)
  change 10*f 1 5 = m*(2*f 0 4)-a*0-b*0-c*0-d*0 at e
  simp only [h₅,mul_zero,sub_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (mul_ne_zero (by decide) h)

/-- If the cubic term of the interpolant is also nonzero, the
next coefficient of L vanishes, even in the cubic-only case. -/
theorem cubic_zero (s : Six (P ∪ N) 0 p q y z w) (t : FiveLaw P N m a b c d f g)
    (h : f 0 3 ≠ 0) : a = 0 := by
  have h₄ := (first s t).2.2.2.2.1
  have h₅ := second s t
  have e := t.x.step 2 (by decide) 5 (by decide) (by decide)
  change 10*f 2 5 = m*(2*f 1 4)-a*(6*f 0 3)-b*0-c*0-d*0 at e
  simp only [h₅,h₄,mul_zero,sub_zero,zero_sub] at e
  have hv : a*(6*f 0 3) = 0 := neg_eq_zero.mp e.symm
  exact (mul_eq_zero.mp hv).resolve_right (mul_ne_zero (by decide) h)

/-- Sextic complement with squared constant parameter. -/
abbrev complement (b c d x : F) := x^6-b*x^3-c*x^2-d*x+b^2

theorem pure_coeff {M : Keys} (hm : M.card = 5) (h : Quintic M 0 0 b c d) :
    b^2*d = 0 ∧ b^2*c-d^2+1 = 0 ∧ b^3-2*c*d = 0 ∧
      -(2*b*d+c^2) = 0 ∧ -2*b*c = 0 := by
  refine quartic_cut hm _ _ _ _ _ ?_
  intro x hx
  have e : x^5+b*x^2+c*x+d = 0 := by rw [h x hx]; ring
  calc
    _ = (x^5+b*x^2+c*x+d)*complement b c d x-x^11+x := by rw [complement]; ring
    _ = 0 := by rw [e,(show ∀ t : F, t^11 = t by decide) x]; ring

theorem pure {M : Keys} (hm : M.card = 5) (h : Quintic M 0 0 b c d) :
    b = 0 ∧ c = 0 ∧ d^2 = 1 := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := pure_coeff hm h
  have hb : b = 0 := by
    by_contra he
    have hc := (mul_eq_zero.mp h₄).resolve_left (mul_ne_zero (by decide : (-2:F) ≠ 0) he)
    simp only [hc,mul_zero,zero_mul,sub_zero] at h₂
    exact pow_ne_zero 3 he h₂
  subst b
  simp only [mul_zero,zero_mul,zero_add,neg_eq_zero] at h₃
  have hc : c = 0 := by
    by_contra he
    exact pow_ne_zero 2 he h₃
  subst c
  refine ⟨rfl,rfl,?_⟩
  calc
    _ = 1-((0:F)^2*0-d^2+1) := by ring
    _ = 1 := by rw [h₁,sub_zero]

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
