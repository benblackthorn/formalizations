module

public import BHSeedTableH
public import BHSeedTableV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section
noncomputable section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

theorem root_value : positive 8 - positive 8 ^ 3 = (Real.sqrt 2 : ℂ) := by
  rw [sub_eq_add_neg, ← conj_root, Complex.add_conj]
  have h : positive 8 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    unfold positive
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  push_cast
  ring

theorem sqrt_square : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem combine (a b : ℤ) :
    val (a,b,0,-b) = (a : ℂ) + b * (Real.sqrt 2 : ℂ) := by
  rw [← root_value]
  simp [val]
  ring

end BHRamification.Eighth
end
