module

public import Cyc22PaleyQuarticSums
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

variable {P N : Keys} {h k r c : F} {A : Polynomial F}

/-- The sign scale is forced to vanish. Neither an equal average of
the words nor disjointness alone suffices for this conclusion. -/
theorem quartic_constant_zero (g : TripleGap P N h k r) (ha : BelowDegree A 5)
    (hp : ∀ i ∈ P, A.eval i + c = 0) (hn : ∀ i ∈ N, A.eval i - c = 0) : c = 0 := by
  by_contra hc
  apply no_triple_gap g
  intro j hj
  let w (i : F) := gapKernel h k r i * i^j
  have he : (∑ i ∈ P ∪ N, A.eval i * w i) = 0 := by
    rw [← quartic_total ha h k r j hj]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    change A.eval i * (gapKernel h k r i * i^j) = 0
    rw [g.gone hi,zero_mul,mul_zero]
  have h₁ : (∑ i ∈ P, A.eval i * w i) = (-c) * ∑ i ∈ P, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eq_neg_of_add_eq_zero_left (hp i hi)]
  have h₂ : (∑ i ∈ N, A.eval i * w i) = c * ∑ i ∈ N, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [sub_eq_zero.mp (hn i hi)]
  rw [Finset.sum_union g.apart,h₁,h₂] at he
  apply mul_left_cancel₀ hc
  change c * ((∑ i ∈ P, w i) - ∑ i ∈ N, w i) = c*0
  rw [mul_zero]
  calc
    _ = -((-c) * (∑ i ∈ P, w i) + c * ∑ i ∈ N, w i) := by ring
    _ = 0 := by rw [he,neg_zero]

theorem quartic_force (g : TripleGap P N h k r) (ha : BelowDegree A 5)
    (hp : ∀ i ∈ P, A.eval i + c = 0) (hn : ∀ i ∈ N, A.eval i - c = 0) :
    A = 0 ∧ c = 0 := by
  have hc := quartic_constant_zero g ha hp hn
  refine ⟨bounded_roots ha (D := P ∪ N) ?_ ?_,hc⟩
  · rw [Finset.card_union_of_disjoint g.apart,g.pos,g.neg]; decide
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · simpa only [hc,add_zero] using hp i hi
  · simpa only [hc,sub_zero] using hn i hi

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
