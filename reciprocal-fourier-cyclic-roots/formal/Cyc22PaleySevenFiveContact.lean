module

public import Cyc22PaleySixFieldCount
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

open Polynomial

/-- The two Pascal polynomials in actual even/odd order. -/
structure Contact (P N : Keys) where
  /-- Degree-four polynomial in the signed contact relation. -/
  A : Polynomial F
  /-- Nonzero polynomial of degree at most one in the signed contact relation. -/
  B : Polynomial F
  top : A.coeff 4 ≠ 0
  height : A.natDegree ≤ 4
  low : B.natDegree ≤ 1
  live : B ≠ 0
  plus : ∀ x ∈ P, A.eval x + B.eval x = 0
  minus : ∀ x ∈ N, A.eval x - B.eval x = 0

variable {P N : Keys}

theorem contact (hp : P.card = 4) (hn : N.card = 4) (h : SixField.Fault 5 2 P N) :
    Nonempty (Contact P N) := by
  obtain ⟨A,B,ha,hb,hb₀,he,ho⟩ := h
  have pa : A.natDegree ≤ 4 := by
    rcases ha with rfl | t
    · simp
    omega
  have pb : B.natDegree ≤ 1 := by
    rcases hb with t | t
    · exact (hb₀ t).elim
    omega
  refine ⟨⟨A,B,?_,pa,pb,hb₀,he,ho⟩⟩
  intro hz
  have pl : A.natDegree ≤ 3 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    by_cases h₄ : i = 4
    · rw [h₄,hz]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h₁ : A+B = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ P ?_ ?_
    · intro x hx
      rw [eval_add,he x hx]
    have := natDegree_add_le A B
    omega
  have h₂ : A-B = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ N ?_ ?_
    · intro x hx
      rw [eval_sub,ho x hx]
    have := natDegree_sub_le A B
    omega
  have h₂' : (2 : Polynomial F) ≠ 0 := by
    intro h
    have hg := congrArg (eval (0:F)) h
    rw [show (2 : Polynomial F) = 1+1 by ring,eval_add,eval_one,eval_zero] at hg
    exact (by decide : (1:F)+1 ≠ 0) hg
  exact hb₀ ((mul_eq_zero.mp (show 2*B = 0 by
    rw [sub_eq_zero.mp h₂,← two_mul] at h₁
    exact h₁)).resolve_left h₂')

theorem Contact.readA (h : Contact P N) (x : F) :
    h.A.eval x = h.A.coeff 0 + h.A.coeff 1*x + h.A.coeff 2*x^2 +
      h.A.coeff 3*x^3 + h.A.coeff 4*x^4 := by
  rw [eval_eq_sum_range' (show h.A.natDegree < 5 from Nat.lt_succ_of_le h.height)]
  simp [Finset.sum_range_succ]

theorem Contact.readB (h : Contact P N) (x : F) :
    h.B.eval x = h.B.coeff 0 + h.B.coeff 1*x := by
  rw [eval_eq_sum_range' (show h.B.natDegree < 2 from Nat.lt_succ_of_le h.low)]
  simp [Finset.sum_range_succ]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
