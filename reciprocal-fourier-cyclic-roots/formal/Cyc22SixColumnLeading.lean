module

public import Cyc22SixColumnCoefficients

/-!
# Read both degrees of the actual leading pencil, including its nonzero top
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

private theorem price {A : Polynomial F} {n : ℕ} (ha : BelowDegree A n) (x : F) :
    A.eval x = ∑ j ∈ Finset.range n, A.coeff j*x^j := by
  have hs : A.support ⊆ Finset.range n := by
    intro i hi
    apply Finset.mem_range.mpr
    rcases ha with he | he
    · rw [he] at hi
      simp at hi
    · by_contra hn
      exact (Polynomial.mem_support_iff.mp hi)
        (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le he (le_of_not_gt hn)))
  rw [Polynomial.eval_eq_sum]
  change (∑ i ∈ A.support, A.coeff i*x^i) = _
  apply Finset.sum_subset hs
  intro j _ hj
  have h : A.coeff j = 0 := by
    by_contra hn
    exact hj (Polynomial.mem_support_iff.mpr hn)
  rw [h,zero_mul]

theorem price_two {B : Polynomial F} (hb : BelowDegree B 2) (x : F) :
    B.eval x = B.coeff 0 + B.coeff 1*x := by
  rw [price hb,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  ring

theorem price_six {A : Polynomial F} (ha : BelowDegree A 6) (x : F) :
    A.eval x = A.coeff 0+A.coeff 1*x+A.coeff 2*x^2+A.coeff 3*x^3+
      A.coeff 4*x^4+A.coeff 5*x^5 := by
  rw [price ha,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- The orientation unit a is fixed by the larger physical layer. -/
structure Oriented (C D : Finset F) where
  /-- Polynomial of degree below six in the oriented contact equations. -/
  A : Polynomial F
  /-- Nonzero polynomial of degree below two in the oriented contact equations. -/
  B : Polynomial F
  /-- Nonzero scalar selecting the orientation of the lower-degree term. -/
  a : F
  unit : a ≠ 0
  left : BelowDegree A 6
  right : BelowDegree B 2
  live : B ≠ 0
  plus : ∀ i ∈ C, A.eval i + a*B.eval i = 0
  minus : ∀ i ∈ D, A.eval i - a*B.eval i = 0

theorem Oriented.leading {C D : Finset F} (s : Oriented C D)
    (hc : C.card = 5) (hd : D.card = 4) : s.A.coeff 5 ≠ 0 := by
  intro hz
  let v := [s.A.coeff 0+s.a*s.B.coeff 0,s.A.coeff 1+s.a*s.B.coeff 1,
    s.A.coeff 2,s.A.coeff 3,s.A.coeff 4]
  have eq (x : F) : atList v x = s.A.eval x+s.a*s.B.eval x := by
    rw [price_six s.left,price_two s.right,hz]
    simp only [v,atList]
    ring
  have e := erase_coeff 5 v rfl hc.ge
    (fun x hx => (eq x).trans (s.plus x hx))
  have all (x : F) : s.A.eval x+s.a*s.B.eval x = 0 := by
    rw [← eq]
    have ha := e (s.A.coeff 0+s.a*s.B.coeff 0) (by simp [v])
    have hb := e (s.A.coeff 1+s.a*s.B.coeff 1) (by simp [v])
    have hc₂ := e (s.A.coeff 2) (by simp [v])
    have hc₃ := e (s.A.coeff 3) (by simp [v])
    have hc₄ := e (s.A.coeff 4) (by simp [v])
    simp only [v,atList,ha,hb,hc₂,hc₃,hc₄,mul_zero,add_zero]
  apply s.live
  apply bounded_roots s.right (D := D) (by rw [hd]; decide)
  intro x hx
  have he : (2*s.a)*s.B.eval x = 0 := by
    calc
      _ = (s.A.eval x+s.a*s.B.eval x)-(s.A.eval x-s.a*s.B.eval x) := by ring
      _ = 0 := by rw [all,s.minus x hx,sub_self]
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide) s.unit)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
