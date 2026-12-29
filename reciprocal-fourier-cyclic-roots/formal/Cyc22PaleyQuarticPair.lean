module

public import Cyc22PaleyQuarticSigns
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Range

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree)

theorem constant_site {B : Polynomial F} (hb : BelowDegree B 1) (i : F) :
    B.eval i = B.coeff 0 := by
  have ht : B.natDegree < 1 := by
    rcases hb with h|h
    · rw [h,Polynomial.natDegree_zero]; decide
    · exact h
  rw [Polynomial.eval_eq_sum_range' ht,Finset.sum_range_one,pow_zero,mul_one]

variable {P N : Keys} {h k r : F} {A B : Polynomial F}

theorem quartic_pair (g : TripleGap P N h k r) (ha : BelowDegree A 5)
    (hb : BelowDegree B 1) (hp : ∀ i ∈ P, A.eval i + B.eval i = 0)
    (hn : ∀ i ∈ N, A.eval i - B.eval i = 0) : A = 0 ∧ B = 0 := by
  have ht := quartic_force g ha (c := B.coeff 0)
    (fun i hi => by rw [← constant_site hb i]; exact hp i hi)
    (fun i hi => by rw [← constant_site hb i]; exact hn i hi)
  refine ⟨ht.1,?_⟩
  apply Legendre.Kary.Signed.C22PrimeNewton.bounded_roots hb (D := P)
  · rw [g.pos]; decide
  · exact fun i _ => (constant_site hb i).trans ht.2

theorem quartic_either (g : TripleGap P N h k r) {a b : ℕ}
    (hs : a+b = 6) (hm : max a b = 5) (ha : BelowDegree A a) (hb : BelowDegree B b)
    (hp : ∀ i ∈ P, A.eval i + B.eval i = 0) (hn : ∀ i ∈ N, A.eval i - B.eval i = 0) :
    A = 0 ∧ B = 0 := by
  rcases (show (a = 5 ∧ b = 1) ∨ (a = 1 ∧ b = 5) by omega) with h|h
  · rw [h.1] at ha
    rw [h.2] at hb
    exact quartic_pair g ha hb hp hn
  · rw [h.1] at ha
    rw [h.2] at hb
    exact (quartic_pair g hb ha (fun i hi => (add_comm _ _).trans (hp i hi))
      (fun i hi => sub_eq_zero.mpr (sub_eq_zero.mp (hn i hi)).symm)).symm

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
