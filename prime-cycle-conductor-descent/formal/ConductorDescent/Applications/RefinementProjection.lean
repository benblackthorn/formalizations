module

public import ConductorDescent.Applications.RefinementFourier
public import ConductorDescent.Applications.MotionProjectors
import ConductorDescent.Applications.MotionRecovery
import ConductorDescent.Applications.MotionSwap
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Independent choices on the two time projections

Evaluate the equation at the frequency not already killed
by the projector. The principal term automatically vanishes.
-/

public section

namespace ConductorDescent.Refinement

open Motion

/-- Reversal changes the sign in the second height mask. -/
@[expose]
def factor (b : Bool) : ℤ := if b then -1 else 1

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {j : ZMod 29}
variable {X Y : Finset (ZMod 29)} {u v : ResidueWord}

private theorem orientation
    (h : Equations (reduction (signed X 1)) (reduction (signed Y 1)) u v)
    (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0) :
    ∃ b, hat ω j (discrepancy (signed X 1) (signed Y (factor b)) u v b) = 0 := by
  rcases h.alternatives hω hj with ha | ha
  · refine ⟨false, ?_⟩
    rw [discrepancy, hat_sub, hat_product hω, hat_product hω]
    exact ha
  have hn : reduction (signed Y (factor true)) = -reduction (signed Y 1) := by
    funext i
    by_cases hi : i.toAdd ∈ Y <;> simp [reduction, signed, factor, hi]
  have hm : hat ω j (-reduction (signed Y 1)) = -hat ω j (reduction (signed Y 1)) := by
    simp only [hat, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
  refine ⟨true, ?_⟩
  rw [discrepancy, hat_sub, hat_product hω, hat_product hω, orient, ite_eq_left rfl, hat_backward,
    orient, ite_eq_left rfl, hat_backward, hn, hm]
  linear_combination -ha

theorem Equations.projected
    (h : Equations (reduction (signed X 1)) (reduction (signed Y 1)) u v) (p : Bool) :
    ∃ b, convolution (projector p)
      (discrepancy (signed X 1) (signed Y (factor b)) u v b) = 0 := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  rcases hat_projector hω p with hp | hp
  · obtain ⟨b, hb⟩ := orientation h hω (show (2 : ZMod 29) ≠ 0 by decide)
    refine ⟨b, three_chars hω ?_ ?_ ?_⟩
    · rw [hat_product hω, hat_projector_zero, zero_mul]
    · rw [hat_product hω, hp, zero_mul]
    rw [hat_product hω, hb, mul_zero]
  obtain ⟨b, hb⟩ := orientation h hω (show (1 : ZMod 29) ≠ 0 by decide)
  refine ⟨b, three_chars hω ?_ ?_ ?_⟩
  · rw [hat_product hω, hat_projector_zero, zero_mul]
  · rw [hat_product hω, hb, mul_zero]
  rw [hat_product hω, hp, zero_mul]

end ConductorDescent.Refinement
