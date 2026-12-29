module

public import Cyc22EraseSplitQuintic

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- At first nonzero moment five, interpolation of the original
   translated mask gives a quintic whose square is one off 0.
   Its coefficients 4 to 0 vanish by a triangular system. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Quartic

/-- Evaluation of a polynomial of degree at most five in descending coefficient order. -/
@[expose] def quint (p u v w z t x : F) := p*x^5+u*x^4+v*x^3+w*x^2+z*x+t

theorem triangular (p u v w z t : F) (nz : p ≠ 0)
    (e : ∀ x, x*((quint p u v w z t x)^2-1)=0) :
    ∀ x : F, quint p u v w z t x = p*x^5 := by
  have tests := top_six 0 (t^2-1) (2*z*t) (2*w*t+z^2) (2*v*t+2*w*z)
    (2*u*t+2*v*z+w^2) (2*p*t+2*u*z+2*v*w) (2*p*z+2*u*w+v^2)
    (2*p*w+2*u*v) (2*p*v+u^2) (2*p*u) (p^2) (by
      intro x
      refine Eq.trans ?_ (e x)
      unfold quint
      ring)
  obtain ⟨a,b,c,d,f,_⟩ := tests
  have cancel (r : F) (h : 2*p*r=0) : r=0 :=
    (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by decide) nz)
  have hu := cancel u a
  have hv := cancel v (by simpa [hu] using b)
  have hw := cancel w (by simpa [hu] using c)
  have hz := cancel z (by simpa [hu,hv] using d)
  have ht := cancel t (by simpa [hu,hv] using f)
  intro x
  simp [quint,hu,hv,hw,hz,ht]

/-- Sum of the interpolation kernels weighted by their nodes. -/
@[expose] def total (P : Finset F) (x : F) := ∑ j ∈ P, j*wedge j x

theorem total_value {P : Finset F} (h : mass P 1=0) (x : F) :
    total P x = if x ∈ P then -x else 0 := by
  have sum : (∑ j ∈ P, j) = 0 := by simpa [mass] using h
  unfold total
  simp only [wedge_value,mul_sub,mul_one,Finset.sum_sub_distrib,sum,zero_sub]
  by_cases inP : x ∈ P
  · rw [ite_eq_left inP,Finset.sum_eq_single x]
    · simp
    · intro j _ ne; simp [ne]
    · exact fun out => (out inP).elim
  · rw [ite_eq_right inP]
    have z : (∑ j ∈ P, j * (if j=x then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have nj : j ≠ x := by intro eqn; subst j; exact inP hj
      simp [nj]
    rw [z,neg_zero]

theorem total_series {P : Finset F} (h1 : mass P 1=0) (h2 : mass P 2=0)
    (h3 : mass P 3=0) (h4 : mass P 4=0) (x : F) :
    total P x =
      mass P 5*x^6 + mass P 6*x^5 + mass P 7*x^4 +
      mass P 8*x^3 + mass P 9*x^2 + mass P 10*x := by
  have h11 : mass P 11=0 := by simpa [mass,fermat] using (show mass P 1=0 from h1)
  have e (j : F) : j*wedge j x =
      j^1*x^10 + j^2*x^9 + j^3*x^8 + j^4*x^7 + j^5*x^6 + j^6*x^5 +
      j^7*x^4 + j^8*x^3 + j^9*x^2 + j^10*x^1 + j^11*x^0 := by
    unfold wedge
    ring
  unfold total
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul]
  unfold mass at h1 h2 h3 h4 h11 ⊢
  rw [h1,h2,h3,h4,h11]
  ring

theorem mask {P : Finset F} (size : P.card=5) (out : 0 ∉ P)
    (h1 : mass P 1=0) (h2 : mass P 2=0) (h3 : mass P 3=0) (h4 : mass P 4=0)
    (x : F) (nx : x ≠ 0) :
    2*mass P 5*x^5 = if x ∈ P then -1 else 1 := by
  let D := quint (2*mass P 5) (2*mass P 6) (2*mass P 7) (2*mass P 8)
    (2*mass P 9) (2*mass P 10+1)
  have record (j : F) : j*D j = j + 2*total P j := by
    rw [total_series h1 h2 h3 h4]
    unfold D quint
    ring
  have values (j : F) (nj : j ≠ 0) : D j = if j ∈ P then -1 else 1 := by
    apply mul_left_cancel₀ nj
    rw [record,total_value h1]
    by_cases hit : j ∈ P <;> simp [hit]; ring
  have eqn (j : F) : j*((D j)^2-1)=0 := by
    by_cases zero : j=0
    · rw [zero,zero_mul]
    rw [values j zero]
    by_cases hit : j ∈ P <;> simp [hit]
  have form : D x = 2*mass P 5*x^5 :=
    triangular _ _ _ _ _ _ (mul_ne_zero (by decide) (fifth_ne size out)) eqn x
  exact form.symm.trans (values x nx)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
