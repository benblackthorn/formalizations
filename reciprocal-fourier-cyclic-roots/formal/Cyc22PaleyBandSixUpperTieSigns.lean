module

public import Cyc22PaleyBandSixUpperTieNoQuartic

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

variable {P N : Keys} {s A B C D m a b c d k : F} {f g : Tape}

theorem low_side (p : Triple P s A B) (hl : f 0 4 = 0)
    (h : ∀ x ∈ P, low f x + k = 0) :
    f 0 0+k+B*f 0 3 = 0 ∧ f 0 1-A*f 0 3 = 0 ∧ f 0 2+s*f 0 3 = 0 := by
  refine quadratic_cut p.size _ _ _ ?_
  intro x hx
  calc
    _ = low f x+k-f 0 3*(x^3-s*x^2+A*x-B) := by rw [low,hl]; ring
    _ = 0 := by rw [h x hx,p.root x hx]; ring

theorem cubic_side (sign : SignedPair P N s A B C D)
    (t : FiveLaw P N m a b c d f g) (hl : f 0 4 = 0) :
    f 0 3 ≠ 0 ∧ s = 0 ∧ C = A ∧ f 0 1 = A*f 0 3 ∧ B ≠ D := by
  obtain ⟨lp,mp,rp⟩ := low_side sign.plus hl (initial t).1
  obtain ⟨ln,mn,rn⟩ := low_side (k := -1) sign.minus hl
    (fun x hx => by rw [← sub_eq_add_neg]; exact (initial t).2 x hx)
  have h : (D-B)*f 0 3 = 2 := by
    calc
      _ = (f 0 0+ -1+D*f 0 3)-(f 0 0+1+B*f 0 3)+2 := by ring
      _ = 2 := by rw [ln,lp]; ring
  have h₂ : (2 : F) ≠ 0 := by decide
  have hn : (D-B)*f 0 3 ≠ 0 := by rw [h]; exact h₂
  have hi : f 0 3 ≠ 0 := (mul_ne_zero_iff.mp hn).2
  refine ⟨hi,?_,?_,sub_eq_zero.mp mp,Ne.symm (sub_ne_zero.mp (mul_ne_zero_iff.mp hn).1)⟩
  · apply mul_right_cancel₀ hi
    apply mul_left_cancel₀ h₂
    calc
      _ = (f 0 2+s*f 0 3)-(f 0 2+ -s*f 0 3) := by ring
      _ = _ := by rw [rp,rn]; ring
  · exact mul_right_cancel₀ hi ((sub_eq_zero.mp mn).symm.trans (sub_eq_zero.mp mp))

theorem centre_three (p : Triple P 0 A B) : Three P A B := by
  refine ⟨p.size,?_⟩
  intro x hx
  simpa only [zero_mul,sub_zero] using p.root x hx

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
