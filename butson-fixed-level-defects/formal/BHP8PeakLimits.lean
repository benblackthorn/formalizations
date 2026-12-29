module

public import BHP8PeakBounds
public import BHP8PeakIndex

import Mathlib.Topology.Order.Basic

public section

/- The same n=floor(r/3) drives both sandwiches. -/
noncomputable section
namespace BHP8.Peak
open Filter
open scoped Real Topology

private theorem band {r : ℕ} (hr : 3 ≤ r) :
    0 < idx 0 r ∧ 3 * idx 0 r ≤ r ∧ r ≤ 3*(idx 0 r + 1) := by
  unfold idx
  omega

theorem circle :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * first r) atTop (𝓝 alpha) := by
  have hi := (even_limit 0).add (error_one 36)
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (even_limit 1) hi ?_ ?_
  · filter_upwards [large] with r hr
    obtain ⟨hn,lo,hi⟩ := band hr
    exact mul_le_mul_of_nonneg_left (first_bounds hn lo hi).1 (Real.sqrt_nonneg _)
  · filter_upwards [large] with r hr
    obtain ⟨hn,lo,hi⟩ := band hr
    have h := mul_le_mul_of_nonneg_left (first_bounds hn lo hi).2 (Real.sqrt_nonneg (r : ℝ))
    rw [mul_add] at h
    exact h

private theorem cube (r : ℕ) (x : ℝ) :
    ((r : ℝ) * Real.sqrt (r : ℝ) * x)^2 = (r : ℝ)^3 * x^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  ring

theorem rotations :
    Tendsto (fun r : ℕ => (r : ℝ)^3 * joint r) atTop (𝓝 (27/π)) := by
  have hi := (rot_limit 0).add (error_two 216)
  rw [add_zero] at hi
  rw [← beta_sq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((rot_limit 1).pow 2) (hi.pow 2) ?_ ?_
  · filter_upwards [large] with r hr
    obtain ⟨hn,lo,hu⟩ := band hr
    change ((r : ℝ) * Real.sqrt (r : ℝ) * rotWt (idx 1 r))^2 ≤ _
    rw [cube]
    exact mul_le_mul_of_nonneg_left (joint_bounds hn lo hu).1 (by positivity)
  · filter_upwards [large] with r hr
    obtain ⟨hn,lo,hu⟩ := band hr
    change _ ≤ ((r : ℝ) * Real.sqrt (r : ℝ) * rotWt (idx 0 r) +
      (r : ℝ) * Real.sqrt (r : ℝ) * (216 / (idx 0 r : ℝ)^2))^2
    rw [← mul_add, cube]
    exact mul_le_mul_of_nonneg_left (joint_bounds hn lo hu).2 (by positivity)

end BHP8.Peak
end
