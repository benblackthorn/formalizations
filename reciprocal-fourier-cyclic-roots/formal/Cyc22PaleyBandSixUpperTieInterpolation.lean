module

public import Cyc22PaleyBandSixUpperTieFifth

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

variable {P N : Keys} {s A B C D m a b c d u w v r k : F} {f g : Tape}

/-- Monic sign polynomial of degree four with all lower coefficients free. -/
abbrev signPoly (u w v r x : F) := x^4+u*x^3+w*x^2+v*x+r

/-- Opposite nonzero constant values of the quartic on the two panels. -/
structure Mono (P N : Keys) (u w v r k : F) : Prop where
  unit : k ≠ 0
  plus : ∀ x ∈ P, signPoly u w v r x+k = 0
  minus : ∀ x ∈ N, signPoly u w v r x+(-k) = 0

theorem monic (t : FiveLaw P N m a b c d f g) (h : f 0 4 ≠ 0) :
    ∃ u w v r k, Mono P N u w v r k ∧
      f 0 3 = f 0 4*u ∧ f 0 2 = f 0 4*w ∧ f 0 1 = f 0 4*v ∧ f 0 0 = f 0 4*r := by
  let p := fun i : ℕ => f 0 i / f 0 4
  have e (i : ℕ) : f 0 i = f 0 4*p i := by dsimp [p]; rw [mul_comm,div_mul_cancel₀ _ h]
  have eq (x : F) : f 0 4 * signPoly (p 3) (p 2) (p 1) (p 0) x = low f x := by
    rw [low,e 0,e 1,e 2,e 3,signPoly]
    ring
  refine ⟨p 3,p 2,p 1,p 0,(f 0 4)⁻¹,⟨inv_ne_zero h,?_,?_⟩,e 3,e 2,e 1,e 0⟩
  · intro x hx
    apply mul_left_cancel₀ h
    rw [mul_add,eq,mul_inv_cancel₀ h,mul_zero]
    exact (initial t).1 x hx
  · intro x hx
    apply mul_left_cancel₀ h
    rw [mul_add,eq,mul_neg,mul_inv_cancel₀ h,mul_zero,← sub_eq_add_neg]
    exact (initial t).2 x hx

theorem interpolate (p : Triple P s A B)
    (h : ∀ x ∈ P, signPoly u w v r x+k = 0) :
    w = A-s*(u+s) ∧ v = (u+s)*A-B ∧ r+k = -(u+s)*B := by
  have he := quadratic_cut p.size (r+k-(-(u+s)*B)) (v-((u+s)*A-B)) (w-(A-s*(u+s))) (by
    intro x hx
    calc
      _ = signPoly u w v r x+k-(x+u+s)*(x^3-s*x^2+A*x-B) := by rw [signPoly]; ring
      _ = 0 := by rw [h x hx,p.root x hx]; ring)
  exact ⟨sub_eq_zero.mp he.2.2,sub_eq_zero.mp he.2.1,sub_eq_zero.mp he.1⟩

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
