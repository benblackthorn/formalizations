module

public import ConductorDescent.Applications.MotionProjectors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# One vanishing test per time projection

For each projector either the first or the second frequency
is killed. Both kill the principal character.
-/

public section

namespace ConductorDescent.Motion

open BinaryOverlap

variable {K : Type*} [Field K] [CharP K 5] {ω : K}

theorem hat_projector_zero (ω : K) (p : Bool) : hat ω 0 (projector p) = 0 := by
  simp only [hat, zero_mul, char_zero, mul_one, ← map_sum, projector_sum, map_zero]

private theorem hat_swap (ω : K) (p : Bool) :
    hat ω 1 (projector (!p)) = hat ω 2 (projector p) := by
  have h₂ : (2 : ZMod 29) ≠ 0 := by decide
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let f := ZMod.castHom (dvd_refl 5) K
  let e := Equiv.mulLeft₀ (2 : ZMod 29) h₂
  unfold hat
  rw [← (e.trans Multiplicative.ofAdd).sum_comp, ← Multiplicative.ofAdd.sum_comp
    (fun i => f (projector p i) * χ ω (2 * i.toAdd))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change f (projector (!p) (Multiplicative.ofAdd (2 * i))) * χ ω (1 * (2 * i)) =
    f (projector p (Multiplicative.ofAdd i)) * χ ω (2 * i)
  rw [projector_swap, one_mul]

theorem hat_projector (hω : IsPrimitiveRoot ω 29) (p : Bool) :
    hat ω 1 (projector p) = 0 ∨ hat ω 2 (projector p) = 0 := by
  have he : convolution (projector p) (projector (!p)) = 0 := funext (projector_product p)
  apply mul_eq_zero.mp
  rw [← hat_swap, ← hat_product hω, he]
  simp [hat]

end ConductorDescent.Motion
