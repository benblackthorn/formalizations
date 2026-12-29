module

public import Cyc22TwelveEntry
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

/-- Membership in the pair of signs. -/
@[expose] def pm (x : K) : Prop := x = 1 ∨ x = -1
/-- Fifth power of a translated indeterminate. -/
@[expose] def eta (a : K) : K[X] := (X - C a)^5

theorem eta_at (a x : K) : (eta a).eval x = (x-a)^5 := by
  simp [eta]

theorem eta_self (a : K) : (eta a).eval a = 0 := by simp [eta_at]

theorem eta_skew (a b : K) : (eta a).eval b = -(eta b).eval a := by
  rw [eta_at, eta_at]
  ring

theorem eta_pm {a x : K} (h : x ≠ a) : pm ((eta a).eval x) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply sq_eq_one_iff.mp
  rw [eta_at, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h)

theorem eta_degree (a : K) : (eta a).natDegree = 5 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [eta, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]

theorem eta_top (a : K) : (eta a).coeff 5 = 1 := by
  have h : (eta a).Monic := (monic_X_sub_C a).pow 5
  simpa only [eta_degree] using h.coeff_natDegree

theorem full_tenth : (∑ x : K, x^10) = -1 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  calc
    _ = ∑ x : K, ((1 : K) - if x = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = 0
      · simp [h]
      · rw [ite_eq_right h, sub_zero]
        exact ZMod.pow_card_sub_one_eq_one h
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
      have hz : (∑ x : K, if x = 0 then (1 : K) else 0) = 1 := by simp
      rw [hz, show Fintype.card K = 11 by simp [K,ZMod.card]]; decide

theorem full_sum {P : K[X]} (hP : P.natDegree ≤ 10) :
    (∑ x : K, P.eval x) = - P.coeff 10 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : (∑ j ∈ Finset.range 10, P.coeff j * ∑ x : K, x^j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < Fintype.card K - 1 := by
      rw [show Fintype.card K = 11 by simp [K,ZMod.card]]
      exact Finset.mem_range.mp hj
    rw [FiniteField.sum_pow_lt_card_sub_one K j hj', mul_zero]
  calc
    _ = ∑ j ∈ Finset.range (10+1), P.coeff j * ∑ x : K, x^j := by
      simp_rw [eval_eq_sum_range' (show P.natDegree < 10+1 by omega)]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_range_succ, hz, full_tenth, zero_add, mul_neg_one]

theorem sum5 {P : K[X]} (hp : P.natDegree ≤ 5) :
    (∑ x : K, P.eval x) = 0 := by
  rw [full_sum (P := P) (by omega),
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < 10 by omega), neg_zero]

theorem sum55 {P Q : K[X]} (hp : P.natDegree ≤ 5) (hq : Q.natDegree ≤ 5) :
    (∑ x : K, P.eval x * Q.eval x) = -(P.coeff 5 * Q.coeff 5) := by
  have h : (P*Q).natDegree ≤ 10 := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  have hc : (P*Q).coeff 10 = _ := coeff_mul_add_eq_of_natDegree_le hp hq
  simpa only [eval_mul, hc] using full_sum h

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
