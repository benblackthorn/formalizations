-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace Commons.Analysis.Convex

open Set

/-- The second derivative of a differentiable convex real function is
nonnegative wherever it exists. Lean's total derivative assigns zero
where the derivative of the first derivative does not exist. -/
theorem deriv2_nonneg_of_convexOn_real {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hfd : ∀ x, DifferentiableAt ℝ f x) : ∀ x, 0 ≤ deriv (deriv f) x := by
  intro x
  have hmonoOn : MonotoneOn (deriv f) Set.univ :=
    hconv.monotoneOn_deriv fun y _ => hfd y
  have hmono : Monotone (deriv f) := monotoneOn_univ.mp hmonoOn
  exact hmono.deriv_nonneg

end Commons.Analysis.Convex
