module

public import Cyc22SquareKeelFactors

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem damp_step (D S : Finset Key) {a : Key} (ha : a∉S)
    (u : Key → Key) (i : ℕ) :
    moments D (damp (insert a S) u) i =
      moments D (damp S u) (i+1) - a*moments D (damp S u) i := by
  unfold moments Cyc22.Shared93.Dual.moment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  unfold damp vane Singleton.nodePoly
  rw [Finset.prod_insert ha,pow_succ]
  ring

theorem damp_both (M N : Finset Key) (u v : Key → Key) (r : ℕ)
    (h : ∀ i : ℕ, i<r → moments M u i + moments N v i=0)
    (S : Finset Key) (i : ℕ) (e : i+S.card<r) :
    moments M (damp S u) i + moments N (damp S v) i=0 := by
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rw [damp_empty,damp_empty]
    exact h i (by simpa using e)
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at e
    rw [damp_step M S ha,damp_step N S ha]
    have z := ih i (by omega)
    have w := ih (i+1) (by omega)
    calc
      _ = (moments M (damp S u) (i+1) + moments N (damp S v) (i+1)) -
            a*(moments M (damp S u) i + moments N (damp S v) i) := by ring
      _ = 0 := by rw [w,z,mul_zero,sub_zero]

end Keel

end Regular

end Grading

end Cyc22.Rect
