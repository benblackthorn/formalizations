module

public import Cyc22DigitsLabelCentralFlatQuadTops

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (eval_range)

variable {C D : Keys} {P Q : Polynomial F}

theorem minority_hit (hd : D.card = 5)
    (hq : Q.degree < ((4 : ℕ) : WithBot ℕ)) (hn : Q ≠ 0) :
    ∃ x ∈ D, Q.eval x ≠ 0 := by
  by_contra h
  apply hn
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq D
  · rw [hd]
    exact hq.trans_le (WithBot.coe_le_coe.mpr (by decide))
  · rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  intro x hx
  rw [Polynomial.eval_zero]
  exact not_ne_iff.mp fun he => h ⟨x,hx,he⟩

/-- On C the sum vanishes, on D it is twice the minority
polynomial. Since deg(P+Q) ≤ 6, the quotient by all six
C nodes is a constant; the five D sites force it nonzero. -/
theorem constant_quotient (hc : C.card = 6) (hd : D.card = 5)
    (hp : P.degree < ((7 : ℕ) : WithBot ℕ)) (hq : Q.degree < ((4 : ℕ) : WithBot ℕ))
    (he : ∀ x ∈ C, P.eval x = -Q.eval x) (ho : ∀ x ∈ D, P.eval x = Q.eval x)
    (hn : Q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∀ x ∈ D, c*(nodesAt C).eval x = 2*Q.eval x := by
  have hs (x : F) (hx : x ∈ D) : (P+Q).eval x = 2*Q.eval x := by
    rw [Polynomial.eval_add,ho x hx,two_mul]
  obtain ⟨z,hz,hi⟩ := minority_hit hd hq hn
  have h₂ : 2*Q.eval z ≠ 0 := mul_ne_zero (by decide : (2 : F) ≠ 0) hi
  have hN : P+Q ≠ 0 := by
    intro h
    apply h₂
    rw [← hs z hz,h,Polynomial.eval_zero]
  have hb : (P+Q).degree < ((7 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt hp (hq.trans_le (WithBot.coe_le_coe.mpr (by decide))))
  have hv (x : F) (hx : x ∈ C) : (P+Q).eval x = 0 := by
    rw [Polynomial.eval_add,he x hx,neg_add_cancel]
  obtain ⟨R,hr,_,hl⟩ := node_quotient hb hN hv
  rw [hc] at hl
  change R.degree < ((1 : ℕ) : WithBot ℕ) at hl
  have hy (x : F) : R.eval x = R.coeff 0 := by
    rw [eval_range hl (by decide)]
    simp only [Finset.sum_range_one,pow_zero,mul_one]
  have hk (x : F) (hx : x ∈ D) : R.coeff 0*(nodesAt C).eval x = 2*Q.eval x := by
    rw [← hs x hx,hr,Polynomial.eval_mul,hy,mul_comm]
  refine ⟨R.coeff 0,?_,hk⟩
  intro h
  apply h₂
  rw [← hk z hz,h,zero_mul]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
