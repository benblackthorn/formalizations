module

public import Cyc22SquareKeelSolve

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem original_distinct {q : ℂ} (hq : IsPrimitiveRoot q 22) {a b : Key}
    (n : a≠b) : W q a≠W q b := by
  intro e
  apply Shared93.W_ne hq (sub_ne_zero.mpr n)
  rw [sub_eq_add_neg,Shared93.W_add hq,e,← Shared93.W_add hq,add_neg_cancel,W_zero]

theorem wave_pivot {q : ℂ} (hq : IsPrimitiveRoot q 22) {i j a b : Key}
    (ij : i≠j) (ab : a≠b) :
    wheel (another q i) (another q j) a b ≠ 0 := by
  unfold wheel another
  rw [← Shared93.W_add hq,← Shared93.W_add hq]
  apply sub_ne_zero.mpr
  apply original_distinct hq
  intro e
  have z : (b-a)*(i-j)=0 := by linear_combination e
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ab)) (sub_ne_zero.mpr ij)) z

theorem at_two (q : ℂ) (d : Key → ℂ) {i j : Key} (ne : i≠j) (z : Key) :
    (∑ t∈({i,j}:Finset Key),d t*W q (-z*t)) =
    d i * another q i z + d j * another q j z := by
  rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton]; rfl

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
