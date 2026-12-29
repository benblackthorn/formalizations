module

public import Cyc22TwelveSingleSevenPencil
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Multiply by X before differentiating. The leading block then has zero derivative in
  characteristic eleven. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

variable {M N : Finset K} {A B : Polynomial K}

theorem short_quotient (h : Pencil M N A B) :
    ∃ P Q : Polynomial K, Q ≠ 0 ∧ 5 ≤ A.natDegree ∧
      P.natDegree ≤ 3 ∧ Q.natDegree ≤ 2 ∧
      X*A^2 = X^11*Q + P ∧ X*B^2 = X*Q + P := by
  obtain ⟨Q,hQ⟩ := shell_dvd h
  have hn : Q ≠ 0 := by
    intro he
    apply distinct_squares h
    rw [hQ, he, mul_zero]
  have hdeg := natDegree_sub_le (A^2) (B^2)
  rw [hQ, natDegree_mul shell_monic.ne_zero hn, shell_degree,
    natDegree_pow, natDegree_pow] at hdeg
  have ha := h.long
  have hb := h.short
  have hq : Q.natDegree ≤ 2 := by omega
  refine ⟨X*(B^2-Q), Q, hn, by omega, ?_, hq, ?_, ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have hu := natDegree_sub_le (B^2) Q
    rw [natDegree_pow] at hu
    omega
  · unfold shell at hQ
    linear_combination X * hQ
  · ring

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
