module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Elimination for the inner translate

The two orientations give equations in the sum and difference
of the central values. No division by their difference is needed.
-/

public section

namespace ConductorDescent.Progression

theorem inner_identity {K : Type*} [CommRing K]
    {a A c C e E t u h : K}
    (h₁ : a + c + e + h = 0) (h₂ : A + C + E + h = 0)
    (h₃ : A + e + t * (c + C) = 0) (h₄ : a + E + u * (c + C) = 0)
    (h₅ : c * A + t + e * C = 0) (h₆ : C * a + u + E * c = 0)
    (hh : h ^ 2 = t + u + 2) :
    ((t + u - 1) * (c - C)) ^ 2 =
      (t + u) * (4 * (t + u + 2) - 2 * (t + u - 1) ^ 2) := by
  have hp : (t + u - 1) * (c + C) = 2 * h := by
    linear_combination h₃ + h₄ - h₁ - h₂
  have he : e * (c - C) = t * (1 - (c + C) * c) := by
    linear_combination c * h₃ - h₅
  have hE : E * (c - C) = -u * (1 - (c + C) * C) := by
    linear_combination h₆ - C * h₄
  have hd : 2 * (E - e) = c - C + (t - u) * (c + C) := by
    linear_combination h₂ - h₃ - h₁ + h₄
  have hs : (c - C) ^ 2 = (t + u) * ((c + C) ^ 2 - 2) := by
    linear_combination 2 * (hE - he) - (c - C) * hd
  rw [mul_pow, hs]
  linear_combination (t + u) * (((t + u - 1) * (c + C) + 2 * h) * hp + 4 * hh)

end ConductorDescent.Progression
