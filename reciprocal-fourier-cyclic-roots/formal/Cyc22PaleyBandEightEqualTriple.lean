module

public import Cyc22PaleyBandSevenParityKernel

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact atValue)

attribute [local instance] primeFact

namespace EqualLow

open BandSeven.Parity

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- Equality of the two threes from a nonzero right null word.
Only the chosen cofactor combination is multiplied by a live entry. -/
private theorem balance (a b c d e f g h i u v t : K)
    (live : u ≠ 0 ∨ v ≠ 0 ∨ t ≠ 0)
    (r : u*a + v*b + t*c = 0) (s : u*d + v*e + t*f = 0)
    (p : u*g + v*h + t*i = 0) :
    a*e*i + b*f*g + c*d*h = a*f*h + b*d*i + c*e*g := by
  apply sub_eq_zero.mp
  rcases live with hu | hv | ht
  · apply mul_left_cancel₀ hu
    rw [mul_zero]
    calc
      _ = (e*i-f*h)*(u*a+v*b+t*c) + (c*h-b*i)*(u*d+v*e+t*f) +
          (b*f-c*e)*(u*g+v*h+t*i) := by ring
      _ = 0 := by rw [r,s,p]; ring
  · apply mul_left_cancel₀ hv
    rw [mul_zero]
    calc
      _ = (f*g-d*i)*(u*a+v*b+t*c) + (a*i-c*g)*(u*d+v*e+t*f) +
          (c*d-a*f)*(u*g+v*h+t*i) := by ring
      _ = 0 := by rw [r,s,p]; ring
  · apply mul_left_cancel₀ ht
    rw [mul_zero]
    calc
      _ = (d*h-e*g)*(u*a+v*b+t*c) + (b*g-a*h)*(u*d+v*e+t*f) +
          (a*e-b*d)*(u*g+v*h+t*i) := by ring
      _ = 0 := by rw [r,s,p]; ring

omit [CharP K 2] in
theorem six_terms (w : Wave K) (l a b c x y z : F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : Failure w {a,b,c} {x,y,z} l) :
    tone w l (a*x+b*y+c*z) + tone w l (a*y+b*z+c*x) + tone w l (a*z+b*x+c*y) =
    tone w l (a*x+b*z+c*y) + tone w l (a*y+b*x+c*z) + tone w l (a*z+b*y+c*x) := by
  obtain ⟨f,⟨u,hu,hf⟩,he⟩ := h
  have hl : f x ≠ 0 ∨ f y ≠ 0 ∨ f z ≠ 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact .inl hf
    · exact .inr (.inl hf)
    · exact .inr (.inr hf)
  have line (r : F) (hr : r ∈ ({a,b,c} : Keys)) :
      f x * w.cell (l*r*x) + f y * w.cell (l*r*y) + f z * w.cell (l*r*z) = 0 := by
    simpa [hxy,hxz,hyz,add_assoc] using he r hr
  have h₀ := balance _ _ _ _ _ _ _ _ _ _ _ _ hl
    (line a (by simp)) (line b (by simp)) (line c (by simp))
  simpa only [tone,mul_add,w.add,← mul_assoc] using h₀

/-- Testing at every scalar frequency recovers the parity of every exponent fibre. -/
theorem probe_six (w : Wave K) {a b c d e f : F}
    (h : ∀ l, tone w l a + tone w l b + tone w l c =
      tone w l d + tone w l e + tone w l f) (t : F) :
    deltaAt K t a + deltaAt K t b + deltaAt K t c =
    deltaAt K t d + deltaAt K t e + deltaAt K t f := by
  have he : (∑ l, (tone w l a + tone w l b + tone w l c) * w.cell (l * -t)) =
      ∑ l, (tone w l d + tone w l e + tone w l f) * w.cell (l * -t) :=
    Finset.sum_congr rfl fun l _ => congrArg (· * w.cell (l * -t)) (h l)
  simpa only [tone,add_mul,Finset.sum_add_distrib,probe_wave,deltaAt] using he

end EqualLow

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
