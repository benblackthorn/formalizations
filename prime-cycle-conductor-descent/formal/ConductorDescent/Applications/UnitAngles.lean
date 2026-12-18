module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Unit phases from real angles

We compare differences of angles inside the open interval from
minus pi to pi, on which a phase determines its argument uniquely.
-/

public section

namespace ConductorDescent

open Complex

/-- A unit phase at a real angle. -/
@[expose]
noncomputable def turn (x : ℝ) : ℂ := exp (x * I)

/-- A real angle gives a number on the unit circle. -/
theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := norm_exp_ofReal_mul_I x

/-- An angle of zero gives the identity phase. -/
theorem turn_zero : turn 0 = 1 := by simp [turn]

/-- The principal argument recovers a unit phase. -/
theorem turn_arg {z : ℂ} (hz : ‖z‖ = 1) : turn z.arg = z := by
  simpa only [turn, hz, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I z

/-- Adding angles multiplies their phases. -/
theorem turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  rw [turn, ofReal_add, add_mul, exp_add]
  rfl

/-- Subtracting angles divides their phases. -/
theorem turn_sub (x y : ℝ) : turn (x - y) = turn x / turn y := by
  rw [turn, ofReal_sub, sub_mul, exp_sub]
  rfl

/-- Powers multiply angles. -/
theorem turn_pow (x : ℝ) (n : ℕ) : turn x ^ n = turn (n * x) := by
  rw [turn, turn, ofReal_mul, ofReal_natCast, mul_assoc, exp_natCast_mul]

/-- The same power rule holds for arbitrary integer exponents. -/
theorem turn_zpow (x : ℝ) (n : ℤ) : turn x ^ n = turn (n * x) := by
  rw [turn, turn, ofReal_mul, ofReal_intCast, mul_assoc, exp_intCast_mul]

/-- Two angles strictly between minus pi and pi cannot give the same
phase unless they agree. -/
theorem turn_inj {x y : ℝ} (hx : |x| < Real.pi) (hy : |y| < Real.pi)
    (he : turn x = turn y) : x = y := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  have h := exp_inj_of_neg_pi_lt_of_le_pi
    (by simpa only [mul_I_im, ofReal_re] using hx₁)
    (by simpa only [mul_I_im, ofReal_re] using hx₂.le)
    (by simpa only [mul_I_im, ofReal_re] using hy₁)
    (by simpa only [mul_I_im, ofReal_re] using hy₂.le) he
  simpa only [mul_I_im, ofReal_re] using congrArg Complex.im h

end ConductorDescent
