module

public import Cyc22ReverseConstant
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The constant pencil and the all-field sum below degree ten. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

variable {M N : Finset F}

theorem constant_pencil (l : Layout M N) (h : SignedPencil M N 7 2)
    (g : SignedPencil M N 6 3 ∨ SignedPencil M N 8 1) : SignedPencil M N 7 1 := by
  obtain ⟨A,B,ha,hb,hn,hM,hN⟩ := h
  by_cases hb₀ : B.natDegree = 0
  · exact ⟨A,B,ha,by omega,hn,hM,hN⟩
  have hb' : B.natDegree = 1 := by omega
  rcases g with ⟨P,Q,hp,hq,hne,gM,gN⟩ | ⟨P,Q,hp,hq,hne,gM,gN⟩
  · by_cases hq₀ : Q.natDegree = 0
    · exact ⟨P,Q,by omega,by omega,hne,gM,gN⟩
    have he := cross (A:=A) (B:=B) (P:=P) (Q:=Q) l (by omega) (by omega) hM hN gM gN
    have da : A.natDegree ≤ 5 := by
      by_cases hz : A = 0
      · rw [hz,natDegree_zero]; decide
      have hh : (A*Q).natDegree ≤ P.natDegree + B.natDegree := by
        rw [he]
        exact natDegree_mul_le
      rw [natDegree_mul hz hne] at hh
      omega
    exact (no_linear l da hb' hM hN).elim
  -- The eight-plus-one pencil alone has room for an extra degree.
  -- Here the second factor in A*Q=P*B is constant, so P loses it.
  have he := cross (A:=A) (B:=B) (P:=P) (Q:=Q) l (by omega) (by omega) hM hN gM gN
  have dp : P.natDegree < 7 := by
    by_cases hz : P = 0
    · rw [hz,natDegree_zero]; decide
    have hh : (P*B).natDegree ≤ A.natDegree + Q.natDegree := by
      rw [← he]
      exact natDegree_mul_le
    rw [natDegree_mul hz hn] at hh
    omega
  exact ⟨P,Q,dp,hq,hne,gM,gN⟩

theorem field_sum (P : Polynomial F) (hd : P.natDegree < 10) :
    (∑ x : F, P.eval x) = 0 := by
  simp_rw [eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hc : i < (Fintype.card F) - 1 := by rw [show Fintype.card F = 11 from ZMod.card 11]; omega
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (K:=F) i hc, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
