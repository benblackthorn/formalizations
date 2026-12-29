module

import Mathlib.Algebra.Polynomial.Roots
public import Cyc22PrimeInterpolation
import Mathlib.Algebra.Polynomial.Degree.Defs

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

variable {A B : Polynomial F} {a b : ℕ} {D E : Finset F}

theorem bounded_roots (h : BelowDegree A a) (hd : a ≤ D.card)
    (hz : ∀ r ∈ D, A.eval r = 0) : A = 0 := by
  rcases h with h|h
  · exact h
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' A D hz (h.trans_le hd)

private theorem degree_two (ha : BelowDegree A a) (hb : BelowDegree B b) :
    BelowDegree (A+B) (max a b) ∧ BelowDegree (A-B) (max a b) := by
  rcases ha with h|h <;> rcases hb with k|k
  · rw [h,k,add_zero,sub_zero]
    exact ⟨.inl rfl,.inl rfl⟩
  · rw [h,zero_add,zero_sub]
    exact ⟨.inr (k.trans_le (le_max_right a b)),
      .inr (by rw [Polynomial.natDegree_neg]; exact k.trans_le (le_max_right a b))⟩
  · rw [k,add_zero,sub_zero]
    exact ⟨.inr (h.trans_le (le_max_left a b)),.inr (h.trans_le (le_max_left a b))⟩
  · have hlt : max A.natDegree B.natDegree < max a b := by omega
    exact ⟨.inr ((Polynomial.natDegree_add_le A B).trans_lt hlt),
      .inr ((Polynomial.natDegree_sub_le A B).trans_lt hlt)⟩

private theorem two_zero (x y : F) (hp : x+y = 0) (hm : x-y = 0) : x = 0 ∧ y = 0 := by
  have he := sub_eq_zero.mp hm
  rw [he,← two_mul] at hp
  have hy := (mul_eq_zero.mp hp).resolve_left (by decide : (2 : F) ≠ 0)
  exact ⟨he.trans hy,hy⟩

private theorem small_one (ha : BelowDegree A a) (hb : BelowDegree B b)
    (hs : min a b ≤ D.card) (hz : ∀ r ∈ D, A.eval r = 0 ∧ B.eval r = 0) :
    A = 0 ∨ B = 0 := by
  rcases min_le_iff.mp hs with h|h
  · exact .inl (bounded_roots ha h (fun r hr => (hz r hr).1))
  · exact .inr (bounded_roots hb h (fun r hr => (hz r hr).2))

/-- No disjointness of D and E. The larger output parity kills
one polynomial combination and the smaller kills a whole block. -/
theorem split_polys (ha : BelowDegree A a) (hb : BelowDegree B b)
    (hs : a+b = D.card+E.card) (hm : max a b = max D.card E.card)
    (hp : ∀ r ∈ D, A.eval r + B.eval r = 0)
    (hn : ∀ r ∈ E, A.eval r - B.eval r = 0) : A = 0 ∧ B = 0 := by
  obtain ⟨hu,hv⟩ := degree_two ha hb
  by_cases hD : E.card ≤ D.card
  · have he : A+B = 0 := bounded_roots hu (by omega : max a b ≤ D.card)
      (fun r hr => by rw [Polynomial.eval_add]; exact hp r hr)
    have hz (r : F) (hr : r ∈ E) : A.eval r = 0 ∧ B.eval r = 0 := by
      refine two_zero _ _ ?_ (hn r hr)
      rw [← Polynomial.eval_add,he,Polynomial.eval_zero]
    rcases small_one ha hb (by omega : min a b ≤ E.card) hz with h|h
    · rw [h,zero_add] at he
      exact ⟨h,he⟩
    · rw [h,add_zero] at he
      exact ⟨he,h⟩
  · have he : A-B = 0 := bounded_roots hv (by omega : max a b ≤ E.card)
      (fun r hr => by rw [Polynomial.eval_sub]; exact hn r hr)
    have hz (r : F) (hr : r ∈ D) : A.eval r = 0 ∧ B.eval r = 0 := by
      refine two_zero _ _ (hp r hr) ?_
      rw [← Polynomial.eval_sub,he,Polynomial.eval_zero]
    have heq := sub_eq_zero.mp he
    rcases small_one ha hb (by omega : min a b ≤ D.card) hz with h|h
    · exact ⟨h,heq.symm.trans h⟩
    · exact ⟨heq.trans h,h⟩

end

end Legendre.Kary.Signed.C22PrimeNewton
