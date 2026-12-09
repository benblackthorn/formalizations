module

public import CensusStatements
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Census

private def first : IntegralEisenstein →+ ZMod 3 where
  toFun x := x.re
  map_zero' := by simp
  map_add' _ _ := by simp

private def second : IntegralEisenstein →+ ZMod 3 where
  toFun x := x.im
  map_zero' := by simp
  map_add' _ _ := by simp

private theorem localRule : ∀ i j : ZMod 3,
    first (integralLetter i * star (integralLetter j)) = 1 - (i-j) ∧
    second (integralLetter i * star (integralLetter j)) = i-j := by decide

/-- A permutation of the sites makes both linear terms cancel modulo three. -/
theorem permutationCongruence : PermutationCongruence := by
  intro ι inst w σ
  classical
  have h := Equiv.sum_comp σ w
  have cancel : ∑ j, (w j - w (σ j)) = 0 := by rw [Finset.sum_sub_distrib, h, sub_self]
  change first _ = _ ∧ second _ = _
  constructor
  · simp only [map_sum, (localRule _ _).1, Finset.sum_sub_distrib, cancel, sub_zero]
    simp
  · simpa only [map_sum, (localRule _ _).2] using cancel

end Census
