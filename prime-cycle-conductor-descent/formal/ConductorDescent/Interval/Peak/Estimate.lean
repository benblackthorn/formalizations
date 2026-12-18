module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Numerical bounds in the full-slot obstruction
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

namespace Full

/-- An eigenvalue large enough to account for the trace of the square
gives the bound n ≤ 72. -/
theorem small {n r L M a : ℝ}
    (np : 0 < n) (large : 4*n^2 ≤ 6*n*r) (row : L+M ≤ 32)
    (pos : 0 < a) (cap : r^2*a^2 ≤ a) (cs : 1 ≤ n*(L+M)*a) : n ≤ 72 := by
  have st : r^2*a ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    rwa [one_mul,mul_assoc,← sq]
  have mid : r^2 ≤ n*(L+M) := by
    apply le_of_mul_le_mul_right _ pos
    exact st.trans cs
  have le : 2*n ≤ 3*r := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*n by positivity)
    nlinarith
  have h : (2*n)^2 ≤ (3*r)^2 :=
    pow_le_pow_left₀ (by positivity) le 2
  apply le_of_mul_le_mul_left _ np
  nlinarith [mul_le_mul_of_nonneg_left row np.le]

/-- Two copies of the largest frequency, and the bound on every
other frequency, cannot account for the norm of a sign matrix. -/
theorem no_spectrum {n x : ℝ} (lo : 43 ≤ n)
    (lower : 1 ≤ 3*x) (upper : n*x^2 ≤ 8)
    (power : n*x ≤ 2*n*x^3 + 4*(3-2*x)) : False := by
  have pos : 0 < x := by linarith
  rcases le_total (3/8) x with h | h
  · nlinarith [mul_le_mul_of_nonneg_right upper pos.le,
      mul_le_mul_of_nonneg_right lo pos.le]
  have s : x^2 ≤ (3/8:ℝ)^2 := pow_le_pow_left₀ pos.le h 2
  have t : n*x^3 ≤ (3/8:ℝ)^2*(n*x) := by
    nlinarith only [mul_le_mul_of_nonneg_right s (show 0 ≤ n*x by
      exact mul_nonneg (by linarith) pos.le)]
  nlinarith [mul_le_mul_of_nonneg_right lo pos.le]

end Full

end ConductorDescent.Interval.Peak
