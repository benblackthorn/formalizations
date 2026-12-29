module

public import Cyc22PaleyBandSixUpperLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

namespace Upper

open IntegralJet

namespace Tied

/-- Initial tape row evaluated through the fourth power. -/
abbrev low (f : Tape) (x : F) :=
  f 0 0 + f 0 1*x + f 0 2*x^2 + f 0 3*x^3 + f 0 4*x^4

/-- Evaluation of a tape row using coefficients through degree nine. -/
abbrev row (f : Tape) (j : ℕ) (x : F) :=
  f j 0 + f j 1*x + f j 2*x^2 + f j 3*x^3 + f j 4*x^4 + f j 5*x^5 +
  f j 6*x^6 + f j 7*x^7 + f j 8*x^8 + f j 9*x^9

variable {P N : Keys} {m a b c d : F} {f g : Tape}

theorem singleton (h : OneRule g) (j : ℕ) (x : F) (hj : j ≤ 5) :
    evaluation g j x = if j = 0 then 1 else 0 := by
  rw [evaluation,Finset.sum_eq_single_of_mem 0 (by decide)]
  · rw [pow_zero,mul_one,h.head j hj]
  · intro k _ hk
    rw [h.off j k (Nat.pos_of_ne_zero hk),zero_mul]

theorem base_row (h : FiveRule f m a b c d) (x : F) :
    evaluation f 0 x = low f x := by
  simp only [evaluation,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
    pow_one,mul_one,h.far 0 5 (by decide),h.far 0 6 (by decide),h.far 0 7 (by decide),
    h.far 0 8 (by decide),h.far 0 9 (by decide),h.far 0 10 (by decide),zero_mul,add_zero,low]

theorem initial (t : FiveLaw P N m a b c d f g) :
    (∀ x ∈ P, low f x+1 = 0) ∧ (∀ x ∈ N, low f x-1 = 0) := by
  constructor
  · intro x hx
    have e := t.eqs.plus 0 (by decide) x hx
    rw [base_row t.x,singleton t.y 0 x (by decide),ite_eq_left rfl] at e
    exact e
  · intro x hx
    have e := t.eqs.minus 0 (by decide) x hx
    rw [base_row t.x,singleton t.y 0 x (by decide),ite_eq_left rfl] at e
    exact e

theorem vanish (t : FiveLaw P N m a b c d f g)
    (j : ℕ) (hj : 0 < j) (hk : j ≤ 5) :
    ∀ x ∈ P ∪ N, row f j x = 0 := by
  intro x hx
  have e : evaluation f j x = 0 := by
    rcases Finset.mem_union.mp hx with hp|hn
    · have a' := t.eqs.plus j hk x hp
      rw [singleton t.y j x hk,ite_eq_right hj.ne',add_zero] at a'
      exact a'
    · have a' := t.eqs.minus j hk x hn
      rw [singleton t.y j x hk,ite_eq_right hj.ne',sub_zero] at a'
      exact a'
  simp only [evaluation,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
    pow_one,mul_one,t.x.far j 10 (by omega),zero_mul,add_zero] at e
  exact e

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
