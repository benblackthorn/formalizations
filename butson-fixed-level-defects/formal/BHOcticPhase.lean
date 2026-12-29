module

public import BHP8ScaleConstants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace BHOcticPhase
open BHPrintedPair.P8 (positive)

/-- The positive eighth root squares to the positive imaginary unit. -/
theorem square : positive 8 ^ 2 = Complex.I := by
  unfold positive
  rw [← Complex.exp_natCast_mul]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- Exponents differing by four give opposite entries. -/
theorem fourth : positive 8 ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, square, Complex.I_sq]

/-- Both Cartesian coordinates of the positive eighth root. -/
theorem root_parts :
    (positive 8).re = Real.sqrt 2 / 2 ∧ (positive 8).im = Real.sqrt 2 / 2 := by
  have e : positive 8 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    unfold positive
    congr 1
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, rfl⟩

end BHOcticPhase
