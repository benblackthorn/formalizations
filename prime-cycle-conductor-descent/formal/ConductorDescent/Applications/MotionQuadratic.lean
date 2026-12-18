module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The two choices of time orientation

At one character, compare the vanishing norms at zero and at
the two opposite shifts. A polynomial identity gives the two
possibilities without dividing by a mask value.
-/

public section

namespace ConductorDescent.Motion

theorem alternatives {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (a b c d x y z w : K)
    (h₀ : a * b + c * d = 0)
    (h₁ : (a + x) * (b + y) + (c + z) * (d + w) = 0)
    (h₂' : (a - x) * (b - y) + (c - z) * (d - w) = 0) :
    a * z - c * x = 0 ∨ b * z - c * y = 0 := by
  have hn : x * y + z * w = 0 := by
    apply mul_left_cancel₀ h₂
    linear_combination h₁ + h₂' - 2 * h₀
  have ht : a * y + b * x + c * w + d * z = 0 := by
    linear_combination h₁ - h₀ - hn
  apply mul_eq_zero.mp
  linear_combination z ^ 2 * h₀ - c * z * ht + c ^ 2 * hn

end ConductorDescent.Motion
