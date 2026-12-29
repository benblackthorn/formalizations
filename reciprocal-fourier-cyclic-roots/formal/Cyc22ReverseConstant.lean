module

public import Cyc22ReverseWronskian

/-! An actual overlap of two signed pencils forces a constant opposite polynomial. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

variable {M N : Finset F} {A B : Polynomial F}

theorem no_linear (l : Layout M N) (ha : A.natDegree ≤ 5)
    (hb : B.natDegree = 1) (hM : ∀ i ∈ M, A.eval i + B.eval i = 0)
    (hN : ∀ i ∈ N, A.eval i - B.eval i = 0) : False := by
  have h : A.natDegree = 5 := by
    by_contra hc
    have hv : A+B = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ M
      (fun i hi => by rw [eval_add]; exact hM i hi)
      ((natDegree_add_le A B).trans_lt (by rw [l.large]; omega))
    have hz : B = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' B N _ (by rw [l.small]; omega)
      intro i hi
      have he := congrArg (eval i) hv
      rw [eval_add, eval_zero, sub_eq_zero.mp (hN i hi), ← two_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (by decide : (2 : F) ≠ 0)
    rw [hz,natDegree_zero] at hb
    contradiction
  obtain ⟨P,hp,he⟩ := signed_quotient l h hb hM hN
  have hh : (block B).natDegree = 4 := by
    rw [block_degree (show B.natDegree ≠ 0 by omega),hb]
  have hd := wr_four hp hh
  rw [← wr_identity he] at hd
  have hn : wr P (block A) ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hd
    contradiction
  have hle := natDegree_le_of_dvd (wr_divides A P) hn
  omega

/-- The Hankel obstruction in cross-product form. -/
theorem cross (l : Layout M N) {P Q : Polynomial F}
    (ha : A.natDegree + Q.natDegree < 9) (hp : P.natDegree + B.natDegree < 9)
    (hM : ∀ i ∈ M, A.eval i + B.eval i = 0)
    (hN : ∀ i ∈ N, A.eval i - B.eval i = 0)
    (gM : ∀ i ∈ M, P.eval i + Q.eval i = 0)
    (gN : ∀ i ∈ N, P.eval i - Q.eval i = 0) : A*Q=P*B := by
  have hc : (M ∪ N).card = 9 := by
    rw [Finset.card_union_of_disjoint l.apart, l.large, l.small]
  apply eq_of_natDegree_lt_card_of_eval_eq' (A*Q) (P*B) (M ∪ N) _
    (max_lt ((natDegree_mul_le).trans_lt (by omega)) ((natDegree_mul_le).trans_lt (by omega)))
  intro x hx
  rw [eval_mul,eval_mul]
  rcases Finset.mem_union.mp hx with h | h
  · rw [eq_neg_of_add_eq_zero_left (hM x h),eq_neg_of_add_eq_zero_left (gM x h)]; ring
  rw [sub_eq_zero.mp (hN x h),sub_eq_zero.mp (gN x h)]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
