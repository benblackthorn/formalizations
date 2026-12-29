module

public import Cyc22SixColumnAffine
public import Cyc22SixColumnLeading
public import Cyc22SixColumnPowers

/-!
# Normalize both signed layers by the same nonzero leading scalar
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree)

private noncomputable def shift (A : Polynomial F) (z l v : F) : Quintic :=
  ⟨v*l^4*(A.coeff 4+5*z*A.coeff 5),
   v*l^3*(A.coeff 3+4*z*A.coeff 4+10*z^2*A.coeff 5),
   v*l^2*(A.coeff 2+3*z*A.coeff 3+6*z^2*A.coeff 4+10*z^3*A.coeff 5),
   v*l*(A.coeff 1+2*z*A.coeff 2+3*z^2*A.coeff 3+4*z^3*A.coeff 4+5*z^4*A.coeff 5),
   v*A.eval z⟩

private theorem shift_eval {A : Polynomial F} (ha : BelowDegree A 6)
    (z l v x : F) (hv : v*(A.coeff 5*l^5) = 1) :
    (shift A z l v).val x = v*A.eval (z+l*x) := by
  calc
    _ = v*A.eval (z+l*x) + (1-v*(A.coeff 5*l^5))*x^5 := by
      simp only [Quintic.val,shift,price_six ha]
      ring
    _ = _ := by rw [hv,sub_self,zero_mul,add_zero]

variable {C D : Finset F}

theorem monic (f : Oriented C D) (r : Pull C D)
    (hc : C.card = 5) (hd : D.card = 4) :
    ∃ P : Quintic, ∃ m n : F, Pencil r.G P m n := by
  let v := (f.A.coeff 5*r.l^5)⁻¹
  have hv : v*(f.A.coeff 5*r.l^5) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (f.leading hc hd) (pow_ne_zero 5 r.unit))
  let m := v*f.a*f.B.coeff 1*r.l
  let n := v*f.a*(f.B.coeff 0+f.B.coeff 1*r.z)
  have he (x : F) : m*x+n = v*(f.a*f.B.eval (r.z+r.l*x)) := by
    rw [price_two f.right]
    unfold m n
    ring
  refine ⟨shift f.A r.z r.l v,m,n,?_,?_⟩
  · intro x hx
    rw [shift_eval f.left _ _ _ x hv,he,← mul_add,f.plus _ ((r.left _).mp hx),mul_zero]
  · intro x hx
    rw [shift_eval f.left _ _ _ x hv,he,← mul_sub,f.minus _ ((r.right _).mp hx),mul_zero]

/-- At this point C,D are back in the original, unshifted coordinates. -/
theorem pattern (f : Oriented C D) (hc : C.card = 5) (hd : D.card = 4)
    (hu : (C ∪ D).card = 9) :
    ∃ z l : F, l ≠ 0 ∧ (∀ x : F, z+l*x ∈ C ↔ x^5 = -1) ∧
      (∀ x : F, z+l*x ∈ D ↔ x^5 = 1 ∧ x ≠ -2) := by
  obtain ⟨r⟩ := pull_exists hc hd hu
  obtain ⟨P,m,n,s⟩ := monic f r hc hd
  obtain ⟨h,hh,a,b⟩ := s.powers
  refine ⟨r.z+r.l*h,r.l*h,mul_ne_zero r.unit (unit_ne hh),?_,?_⟩
  · intro x
    rw [show r.z+r.l*h+r.l*h*x = r.z+r.l*(h+h*x) by ring,← r.left,a]
  · intro x
    rw [show r.z+r.l*h+r.l*h*x = r.z+r.l*(h+h*x) by ring,← r.right,b]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
