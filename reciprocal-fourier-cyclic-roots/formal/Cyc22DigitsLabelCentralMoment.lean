module

public import Cyc22DigitsLabelCentralJoin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {a b : ℕ} {C D : Keys} {P Q : Polynomial F}

theorem eval_range (h : P.degree < (a : WithBot ℕ)) (ha : 0 < a) (x : F) :
    P.eval x = ∑ i ∈ Finset.range a, P.coeff i * x ^ i := by
  apply Polynomial.eval_eq_sum_range'
  by_cases hz : P = 0
  · rw [hz,Polynomial.natDegree_zero]
    exact ha
  · rw [Polynomial.degree_eq_natDegree hz] at h
    exact WithBot.coe_lt_coe.mp h

/-- Include all eleven terms, including the constant coefficient.
The first unlicensed monomial has degree ten. -/
theorem field_zero (h : P.degree < (a : WithBot ℕ)) (ha : 0 < a)
    (i : ℕ) (hi : i+a ≤ 10) : (∑ x : F, P.eval x * x^i) = 0 := by
  simp only [eval_range h ha,Finset.sum_mul,mul_assoc,← pow_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h' : j+i < Fintype.card F - 1 := by
    rw [ZMod.card]
    have hj' := Finset.mem_range.mp hj
    omega
  rw [← Finset.mul_sum,FiniteField.sum_pow_lt_card_sub_one F _ h',mul_zero]

theorem on_overlap (he : ∀ x ∈ C, P.eval x = -Q.eval x)
    (ho : ∀ x ∈ D, P.eval x = Q.eval x) {u : F} (hu : u ∈ C ∩ D) :
    Q.eval u = 0 := by
  obtain ⟨hc,hd⟩ := Finset.mem_inter.mp hu
  have h : (2 : F) * Q.eval u = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp ((ho u hd).symm.trans (he u hc))
  exact (mul_eq_zero.mp h).resolve_left (by decide)

theorem restrict_sum (he : ∀ x ∈ C, P.eval x = -Q.eval x)
    (ho : ∀ x ∈ D, P.eval x = Q.eval x) (f : F → F)
    (hh : ∀ x, x ∉ C ∪ D → f x = 0)
    (hp : (∑ x : F, P.eval x * f x) = 0) (hq : (∑ x : F, Q.eval x * f x) = 0) :
    (∑ x ∈ D, Q.eval x * f x) = 0 := by
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  rw [mul_zero]
  calc
    _ = ∑ x ∈ D, (P.eval x + Q.eval x) * f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ho x hx,← two_mul,mul_assoc]
    _ = ∑ x : F, (P.eval x + Q.eval x) * f x := by
      refine Finset.sum_subset (Finset.subset_univ D) fun x _ hd => ?_
      by_cases hc : x ∈ C
      · rw [he x hc,neg_add_cancel,zero_mul]
      · rw [hh x (fun h => (Finset.mem_union.mp h).elim hc hd),mul_zero]
    _ = 0 := by simp only [add_mul,Finset.sum_add_distrib,hp,hq,add_zero]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
