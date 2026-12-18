module

public import ConductorDescent.Applications.MiddleLevels
public import ConductorDescent.Applications.MiddleTransform
import ConductorDescent.Applications.RefinementFourier

/-!
# The displacement equations at the two frequencies

Read the directed products at the reciprocal frequency to
put the upper level first. At a nonprincipal frequency the
two classes add to zero, fixing both outer entries from the
class transform and the two middle entries.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {j : ZMod 29}
variable {U V : Heights} {a b : ℤ}

theorem opposite (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) (h : Band U a 3) :
    hat ω j (classTwo U a) = -hat ω j (classOne U a) := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← Refinement.hat_add, classes h, hat, ← Finset.mul_sum,
    char_sum hω hj, mul_zero]

private theorem low (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) (h : Band U a 3) :
    hat ω j (level U a) = -hat ω j (classOne U a) - hat ω j (level U (a + 2)) := by
  rw [← opposite hω hj h, classTwo, Refinement.hat_add, add_sub_cancel_left]

private theorem high (ω : K) (j : ZMod 29) (U : Heights) (a : ℤ) :
    hat ω j (level U (a + 3)) = hat ω j (classOne U a) - hat ω j (level U (a + 1)) := by
  rw [classOne, Refinement.hat_add, add_sub_cancel_left]

private theorem top (hω : IsPrimitiveRoot ω 29) (j : ZMod 29)
    (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V) :
    hat ω j (level U (a + 3)) * hat ω (-j) (level U a) +
      hat ω j (level V (b + 3)) * hat ω (-j) (level V b) = 0 := by
  have he : outer U a 3 + outer V b 3 = 0 := funext (extreme h g hc)
  have ht := congrArg (hat ω (-j)) he
  simpa only [outer, Refinement.hat_add, Refinement.hat_cross hω, neg_neg,
    Nat.cast_ofNat, show hat ω (-j) 0 = 0 by simp [hat]] using ht

private theorem penult (hω : IsPrimitiveRoot ω 29) (j : ZMod 29)
    (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V) :
    hat ω j (level U (a + 2)) * hat ω (-j) (level U a) +
      hat ω j (level U (a + 3)) * hat ω (-j) (level U (a + 1)) +
      (hat ω j (level V (b + 2)) * hat ω (-j) (level V b) +
      hat ω j (level V (b + 3)) * hat ω (-j) (level V (b + 1))) = 0 := by
  have ht := congrArg (hat ω (-j)) (pooled h g hc)
  simpa only [second, Refinement.hat_add, Refinement.hat_cross hω, neg_neg,
    show hat ω (-j) 0 = 0 by simp [hat]] using ht

theorem steps (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0)
    (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V) :
    Steps (hat ω j (classOne U a)) (hat ω (-j) (classOne U a))
      (hat ω j (level U (a + 1))) (hat ω (-j) (level U (a + 1)))
      (hat ω j (level U (a + 2))) (hat ω (-j) (level U (a + 2)))
      (hat ω j (classOne V b)) (hat ω (-j) (classOne V b))
      (hat ω j (level V (b + 1))) (hat ω (-j) (level V (b + 1)))
      (hat ω j (level V (b + 2))) (hat ω (-j) (level V (b + 2))) := by
  have hj' := neg_ne_zero.mpr hj
  constructor
  · simpa only [neg_neg] using Refinement.norm_zero hω hj' (flat h g hc)
  · rw [← high, ← low hω hj' h, ← high, ← low hω hj' g]
    exact top hω j h g hc
  · rw [← high, ← low hω hj h, ← high, ← low hω hj g]
    simpa only [neg_neg] using top hω (-j) h g hc
  · rw [← low hω hj' h, ← high, ← low hω hj' g, ← high]
    exact penult hω j h g hc
  rw [← low hω hj h, ← high, ← low hω hj g, ← high]
  simpa only [neg_neg] using penult hω (-j) h g hc

end ConductorDescent.MiddleMasks
