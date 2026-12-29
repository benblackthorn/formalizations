module

public import Cyc22PlaneFifth
import Mathlib.Algebra.Polynomial.Roots

/-! A ten-point identity with residual degree at most nine. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Polynomial

theorem correction_degree (p b : Polynomial F) (hb : b.natDegree ≤ 2) :
    (b * b - C (p.coeff 5 * p.coeff 5)).natDegree ≤ 4 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by omega)
  · rw [natDegree_C]
    decide

theorem five_product {P N : Keys} {p b : Polynomial F} {h : F}
    (ht : (P ∪ N).card = 10) (hole : h ∉ P ∪ N) (hp : p.natDegree ≤ 5)
    (hb : b.natDegree ≤ 2) (pos : ∀ x ∈ P, p.eval x + b.eval x = 0)
    (neg : ∀ x ∈ N, p.eval x - b.eval x = 0) :
    (p - principal p h) * (p + principal p h) = b * b - C (p.coeff 5 * p.coeff 5) := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P ∪ N)
  · intro x hx
    have wh : x ≠ h := fun e => hole (e ▸ hx)
    have z : p.eval x * p.eval x - b.eval x * b.eval x = 0 := by
      calc
        _ = (p.eval x - b.eval x) * (p.eval x + b.eval x) := by ring
        _ = 0 := by
          rcases Finset.mem_union.mp hx with q | q
          · rw [pos x q, mul_zero]
          · rw [neg x q, zero_mul]
    have r : (principal p h).eval x * (principal p h).eval x =
        p.coeff 5 * p.coeff 5 := by
      simp only [principal, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      calc
        _ = p.coeff 5 * p.coeff 5 * ((x - h) ^ 5) ^ 2 := by ring
        _ = _ := by rw [square_fifth wh, mul_one]
    simp only [eval_sub, eval_add, eval_mul, eval_C]
    calc
      _ = (p.eval x * p.eval x - b.eval x * b.eval x) -
        ((principal p h).eval x * (principal p h).eval x -
          p.coeff 5 * p.coeff 5) := by ring
      _ = 0 := by rw [z, r, sub_self, sub_zero]
  · have a := lower_degree hp h
    have bnd := (natDegree_add_le p (principal p h)).trans (max_le hp (bound_principal p h))
    have d : ((p - principal p h) * (p + principal p h)).natDegree ≤ 9 :=
      natDegree_mul_le.trans (by omega)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have r := correction_degree p b hb
    omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
