module

public import ConductorDescent.Applications.Tilting

/-!
# Two visits to the identity phase

A moving unit letter attains the value one twice with the value minus
one at the midpoint. If every letter at both endpoints is a fifth root,
all the midpoint letters are tenth roots.
-/

public section

namespace ConductorDescent

open Real

private theorem turn_quotient {z : ℂ} (hz : ‖z‖ = 1) (x : ℝ) :
    z * turn (x - z.arg) = turn x := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [turn_sub, turn_arg hz, mul_div_cancel₀ _ hn]

/-- At two parameter values the chosen letter equals one, and at their
midpoint it equals minus one. -/
theorem two_turns {z : ℂ} (hz : ‖z‖ = 1) {h : ℂ → ℝ} (hm : h (z ^ 5) ≠ 0) :
    ∃ s t : ℝ, tilt 5 h s z = 1 ∧ tilt 5 h t z = 1 ∧ tilt 5 h ((s + t) / 2) z = -1 := by
  let s := (0 - z.arg) / h (z ^ 5)
  let t := (2 * π - z.arg) / h (z ^ 5)
  have hs : s * h (z ^ 5) = 0 - z.arg := div_mul_cancel₀ _ hm
  have ht : t * h (z ^ 5) = 2 * π - z.arg := div_mul_cancel₀ _ hm
  have hp : (s + t) / 2 * h (z ^ 5) = π - z.arg := by
    rw [div_mul_eq_mul_div, add_mul, hs, ht]
    ring
  refine ⟨s, t, ?_, ?_, ?_⟩
  · rw [tilt, hs, turn_quotient hz, turn_zero]
  · rw [tilt, ht, turn_quotient hz, turn, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I]
  · rw [tilt, hp, turn_quotient hz, turn, Complex.exp_pi_mul_I]

/-- When the two endpoints are fifth roots, the midpoint is a tenth root. -/
theorem midpoint_tenth {h : ℂ → ℝ} {s t : ℝ} {z : ℂ}
    (hs : tilt 5 h s z ^ 5 = 1) (ht : tilt 5 h t z ^ 5 = 1) :
    tilt 5 h ((s + t) / 2) z ^ 10 = 1 := by
  rw [show 10 = 2 * 5 from rfl, pow_mul, tilt_midpoint, mul_pow, hs, ht, mul_one]

end ConductorDescent
