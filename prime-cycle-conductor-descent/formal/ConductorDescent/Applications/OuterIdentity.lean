module

public import ConductorDescent.Applications.TimeConjugation
import Mathlib.Tactic.LinearCombination

/-!
# Elimination for the outer translate

The first equation and its conjugate have a determinant
divisible by y²−1. Away from these two exceptional values,
substitution in the second equation gives a quadratic in y.
-/

public section

namespace ConductorDescent.Progression

variable {K : Type*} [Field K] {x X y z w h : K}

private theorem solve_first (hu : z * w = 1) (hy : y ^ 2 ≠ 1)
    (ha : (y - h) * x + z * (1 - h * y) * X = 1 + 2 * z * y + y ^ 2)
    (hb : (y - h) * X + w * (1 - h * y) * x = 1 + 2 * w * y + y ^ 2) :
    (1 - h ^ 2) * x = y + h + z * (1 + h * y) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hy)
  linear_combination (y - h) * ha - z * (1 - h * y) * hb +
    ((1 - h * y) ^ 2 * x - 2 * y * (1 - h * y)) * hu

variable [CharP K 5]

private theorem substitute (hu : z * w = 1) (hh : z + w = h)
    (hs : y = 2 * h * x * X + (1 + z * y) * X + (1 + w * y) * x)
    (ha : (1 - h ^ 2) * x = y + h + z * (1 + h * y))
    (hb : (1 - h ^ 2) * X = y + h + w * (1 + h * y)) :
    h ^ 3 * (1 + y ^ 2) + (3 - h ^ 4) * y = 0 := by
  let a := 1 - h ^ 2
  let b := y + h
  let c := 1 + h * y
  have he : y * a ^ 2 = 2 * h * (b + z * c) * (b + w * c) +
      a * ((1 + z * y) * (b + w * c) + (1 + w * y) * (b + z * c)) := by
    change a * x = b + z * c at ha
    change a * X = b + w * c at hb
    rw [← ha, ← hb]
    linear_combination a ^ 2 * hs
  have h₁ : (b + z * c) * (b + w * c) = b ^ 2 + h * b * c + c ^ 2 := by
    linear_combination b * c * hh + c ^ 2 * hu
  have h₂ : (1 + z * y) * (b + w * c) + (1 + w * y) * (b + z * c) =
      2 * b + h * c + h * y * b + 2 * y * c := by
    linear_combination (c + y * b) * hh + 2 * y * c * hu
  rw [mul_assoc (2 * h), h₁, h₂] at he
  unfold a b c at he
  linear_combination -he - (h * (1 + y ^ 2) + 2 * h ^ 2 * y) * five_zero K

theorem outer_identity (hu : z * w = 1) (hh : z + w = h) (hy : y ^ 2 ≠ 1)
    (ha : (y - h) * x + z * (1 - h * y) * X = 1 + 2 * z * y + y ^ 2)
    (hb : (y - h) * X + w * (1 - h * y) * x = 1 + 2 * w * y + y ^ 2)
    (hs : y = 2 * h * x * X + (1 + z * y) * X + (1 + w * y) * x) :
    h ^ 3 * (1 + y ^ 2) + (3 - h ^ 4) * y = 0 :=
  substitute hu hh hs (solve_first hu hy ha hb)
    (solve_first ((mul_comm w z).trans hu) hy hb ha)

end ConductorDescent.Progression
