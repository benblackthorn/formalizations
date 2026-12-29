module

public import Cyc22PaleySixFieldPaired
import Mathlib.Algebra.Polynomial.Degree.Operations

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Both evaluation words use the same affine rearrangement. The
coefficient is rescaled rather than dropped, even at normalized zero. -/
theorem chart_face {P N : Keys} {a : ℕ} (ha : a ≤ 5) (hp : P.card = 3) (f : Face a P N) :
    ∃ (p d t : F) (W : Keys) (u v c : F),
      d ≠ 0 ∧ (t = 2 ∨ t = 3) ∧ c ≠ 0 ∧
      P = arcs p d (tri t) ∧ N = arcs p d W ∧ W.card = N.card ∧
      (a = 4 → u = 0) ∧ ∀ x ∈ W, (u*x+v)*cubic t x = c := by
  obtain ⟨A,hA,s,hs,h₁,h₂⟩ := f
  obtain ⟨p,d,t,W,hd,ht,he,hg,hn⟩ := paired_frame hp N
  rw [he] at h₁
  rw [hg] at h₂
  obtain ⟨b,hb⟩ := frame_values hd ht (show A.natDegree < 5 by omega) h₁
  refine ⟨p,d,t,W,A.coeff 4*d^4,(A.coeff 4*p+b)*d^3,-s-s,
    hd,ht,?_,he,hg,hn,?_,?_⟩
  · exact (show ∀ z : F, z ≠ 0 → -z-z ≠ 0 by decide) s hs
  · intro hx
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show A.natDegree < 4 by omega),zero_mul]
  · intro x hx
    have hy := hb (p+x*d)
    rw [h₂ _ (arc_mem p d hx)] at hy
    rw [hy,cubic]
    ring

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
