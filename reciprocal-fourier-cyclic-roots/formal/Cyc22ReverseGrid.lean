module

public import Cyc22ReverseHoles
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic

/-! A signed linear pencil through all nine points gives an exact all-field polynomial quotient. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

variable {M N : Finset F} {A B : Polynomial F}

theorem field_factor (Z : Polynomial F) (h : ∀ x : F, Z.eval x = 0) :
    (X^11-X : Polynomial F) ∣ Z := by
  have hd : (X^11-X : Polynomial F).natDegree = 11 := natDegree_X_pow_sub_X (by decide)
  have hm : (X^11-X : Polynomial F).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (show (1 : ℕ) < 11 by decide))
  have hn : (X^11-X : Polynomial F) ≠ 1 := by
    intro e
    rw [e, natDegree_one] at hd
    contradiction
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ ?_ ?_
  · intro x _
    have he : x^11 = x := ZMod.pow_card x
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, eval_sub, eval_pow, eval_X,
      he, sub_self, zero_mul, sub_zero, h]
  rw [Finset.card_univ, show Fintype.card F = 11 from ZMod.card 11]
  exact (natDegree_modByMonic_lt Z hm hn).trans_eq hd

/-- Product of the squared polynomial and the quadratic with roots one and minus one. -/
@[expose] noncomputable def block (W : Polynomial F) := (X^2-1) * W^2

theorem block_degree (ha : A.natDegree ≠ 0) : (block A).natDegree = 2 + 2*A.natDegree := by
  have hn : A ≠ 0 := fun e => ha (by rw [e,natDegree_zero])
  have hd : (X^2-1 : Polynomial F).natDegree = 2 := by
    have hlt : (1 : Polynomial F).natDegree < (X^2 : Polynomial F).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hh : (X^2-1 : Polynomial F) ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hd
    contradiction
  rw [block, natDegree_mul hh (pow_ne_zero 2 hn), hd, natDegree_pow]

theorem signed_quotient (l : Layout M N) (ha : A.natDegree = 5)
    (hb : B.natDegree = 1) (hM : ∀ i ∈ M, A.eval i + B.eval i = 0)
    (hN : ∀ i ∈ N, A.eval i - B.eval i = 0) :
    ∃ P : Polynomial F, P.natDegree = 1 ∧ block A - block B = (X^11-X)*P := by
  have hd : (block A - block B).natDegree = 12 := by
    have h₀ := block_degree (show A.natDegree ≠ 0 by omega)
    have h₁ := block_degree (show B.natDegree ≠ 0 by omega)
    have hs : (block B).natDegree < (block A).natDegree := by omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hs, h₀, ha]
  have hv (x : F) : (block A - block B).eval x = 0 := by
    simp only [block, eval_sub, eval_mul, eval_pow, eval_X, eval_one]
    by_cases hx : x = 1
    · rw [hx]; ring
    by_cases hy : x = -1
    · rw [hy]; ring
    rcases Finset.mem_union.mp ((l.cover x).mpr ⟨hx,hy⟩) with h | h
    · rw [eq_neg_of_add_eq_zero_left (hM x h)]; ring
    rw [sub_eq_zero.mp (hN x h)]; ring
  obtain ⟨P,hP⟩ := field_factor _ hv
  refine ⟨P,?_,hP⟩
  have hne : (X^11-X : Polynomial F) * P ≠ 0 := by
    intro e
    rw [hP,e,natDegree_zero] at hd
    contradiction
  obtain ⟨hn,hq⟩ := mul_ne_zero_iff.mp hne
  rw [hP,natDegree_mul hn hq,natDegree_X_pow_sub_X (by decide)] at hd
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
