module

public import Cyc22DigitsLabelCentralFlatJetDuoRowCover
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- On the low tests the unsigned complete-field part
vanishes in F₁₁, not in the original cyclotomic ring. -/
abbrev Narrow (N : Keys) (u v h k : F) (f : F → F) : Prop :=
  lens N u v h k f = -2*∑ x ∈ N, fourRoot u v h k x*f x

variable {f g : F → F}

theorem Narrow.plus (a : Narrow N u v h k f) (e : Narrow N u v h k g) :
    Narrow N u v h k (fun x => f x+g x) := by
  unfold Narrow lens at a e ⊢
  simp only [mul_add,Finset.sum_add_distrib,a,e]

theorem Narrow.times (a : Narrow N u v h k f) (r : F) :
    Narrow N u v h k (fun x => r*f x) := by
  unfold Narrow lens at a ⊢
  calc
    _ = r*(∑ x, fieldInk N x * fourRoot u v h k x * f x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [a]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem narrow_poly (N : Keys) (u v h k a b c d e : F) :
    Narrow N u v h k (fun x => a+b*x+c*x^2+d*x^3+e*x^4) := by
  have hp (j : ℕ) (hj : j ≤ 5) : Narrow N u v h k (fun x => x^j) :=
    lens_pow N u v h k hj
  have hs := ((((hp 0 (by decide)).times a).plus
    ((hp 1 (by decide)).times b)).plus ((hp 2 (by decide)).times c)).plus
    ((hp 3 (by decide)).times d)
  simpa only [pow_zero,mul_one,pow_one] using hs.plus ((hp 4 (by decide)).times e)

theorem narrow_square (N : Keys) (u v h k a b c : F) :
    Narrow N u v h k (qArc a b c) := by
  simpa only [qArc,zero_mul,add_zero] using narrow_poly N u v h k a b c 0 0

theorem narrow_cube (N : Keys) (u v h k a b c d : F) :
    Narrow N u v h k (uArc a b c d) := by
  simpa only [uArc,zero_mul,add_zero] using narrow_poly N u v h k a b c d 0

theorem narrow_product (N : Keys) (u v h k a b c d e f : F) :
    Narrow N u v h k (fun x => qArc a b c x*qArc d e f x) := by
  have hp := narrow_poly N u v h k (a*d) (a*e+b*d) (a*f+b*e+c*d) (b*f+c*e) (c*f)
  have he : (fun x => qArc a b c x*qArc d e f x) =
      fun x => a*d+(a*e+b*d)*x+(a*f+b*e+c*d)*x^2+(b*f+c*e)*x^3+c*f*x^4 := by
    funext x
    unfold qArc
    ring
  rw [he]
  exact hp

theorem Narrow.zero (hn : Narrow N u v h k f) (he : lens N u v h k f = 0) :
    (∑ x ∈ N, fourRoot u v h k x*f x) = 0 :=
  (mul_eq_zero.mp (hn.symm.trans he)).resolve_left (by decide)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
