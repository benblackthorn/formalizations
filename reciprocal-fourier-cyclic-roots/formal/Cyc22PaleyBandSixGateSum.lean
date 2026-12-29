module

import Mathlib.Algebra.Order.Ring.Star
import Cyc22SixSingleCubic
public import Cyc22PaleySixFieldPascal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Card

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

namespace Gate

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree split_polys)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming cubic_root → difference

theorem trace {c d e f : F} {S : Keys} (h : S.card = 3)
    (hz : ∀ x ∈ S, c*x^3+d*x^2+e*x+f = 0) :
    c*(∑ x ∈ S, x)+d = 0 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp h
  have hx := hz x (by simp)
  have u := difference hxy hx (hz y (by simp))
  have v := difference hxz hx (hz z (by simp))
  rw [Finset.sum_insert (show x ∉ ({y,z} : Keys) by simp [hxy,hxz]),
    Finset.sum_insert (show y ∉ ({z} : Keys) by simp [hyz]),Finset.sum_singleton]
  refine (mul_eq_zero.mp (show (y-z)*(c*(x+(y+z))+d) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hyz)
  calc
    _ = (c*(x^2+x*y+y^2)+d*(x+y)+e)-(c*(x^2+x*z+z^2)+d*(x+z)+e) := by ring
    _ = 0 := by rw [u,v,sub_self]

/-- A signed relation on two actual three-sets has a genuine cubic
term; this does not require the two sets to be disjoint. -/
theorem same_sum {P N : Keys} (hp : P.card = 3) (hn : N.card = 3)
    (h : Fault 4 2 P N) : (∑ x ∈ P, x) = ∑ x ∈ N, x := by
  obtain ⟨A,B,ha,hb,he,hu,hv⟩ := h
  have hA : A.natDegree < 4 := by
    rcases ha with h|h
    · simp [h]
    exact h
  have hB : B.natDegree < 2 := hb.resolve_left he
  have hc : A.coeff 3 ≠ 0 := by
    intro hh
    have h₃ : BelowDegree A 3 := by
      by_cases hz : A = 0
      · exact .inl hz
      right
      have hne : A.coeff A.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hz
      by_contra hg
      rw [show A.natDegree = 3 by omega] at hne
      exact hne hh
    exact he (split_polys (D := P) (E := N) h₃ (.inr (by omega) : BelowDegree B 3)
      (by omega) (by omega) hu hv).2
  have eval_A (x : F) :
      A.eval x = A.coeff 3*x^3+A.coeff 2*x^2+A.coeff 1*x+A.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' hA]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    ring
  have eval_B (x : F) : B.eval x = B.coeff 1*x+B.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' hB]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    ring
  have u := trace (c := A.coeff 3) (d := A.coeff 2)
    (e := A.coeff 1+B.coeff 1) (f := A.coeff 0+B.coeff 0) hp (by
      intro x hx
      rw [← hu x hx,eval_A,eval_B]
      ring)
  have v := trace (c := A.coeff 3) (d := A.coeff 2)
    (e := A.coeff 1-B.coeff 1) (f := A.coeff 0-B.coeff 0) hn (by
      intro x hx
      rw [← hv x hx,eval_A,eval_B]
      ring)
  exact mul_left_cancel₀ hc (add_right_cancel (u.trans v.symm))

end Gate

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
