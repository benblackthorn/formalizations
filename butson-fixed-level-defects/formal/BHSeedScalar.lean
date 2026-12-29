module

public import BHOcticPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

/-- Coefficients in the integral basis 1, ζ, ζ², ζ³. -/
abbrev Dig := ℤ × ℤ × ℤ × ℤ

/-- Addition of the four coefficients. -/
@[expose] def plus (a b : Dig) : Dig := a + b

/-- Multiplication with ζ⁴ = −1. -/
@[expose] def times (x y : Dig) : Dig :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e-b*h-c*g-d*f,a*f+b*e-c*h-d*g,a*g+b*f+c*e-d*h,a*h+b*g+c*f+d*e)

/-- Conjugation fixes the first component and interchanges the odd ones with signs. -/
@[expose] def bar (x : Dig) : Dig := (x.1,-x.2.2.2,-x.2.2.1,-x.2.1)

noncomputable section

/-- The complex value of the four coefficients. -/
@[expose] def val (x : Dig) : ℂ :=
  (x.1 : ℂ) + x.2.1 * positive 8 + x.2.2.1 * positive 8 ^ 2 + x.2.2.2 * positive 8 ^ 3

export BHOcticPhase (square fourth)

theorem conj_root : conj (positive 8) = -(positive 8 ^ 3) := by
  have u : positive 8 ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ u
  rw [neg_mul, ← pow_succ, fourth, neg_neg, Complex.conj_mul']
  have q : ‖positive 8‖ = 1 := by
    unfold positive
    rw [Complex.norm_exp]
    norm_num [Complex.div_re, Complex.div_im]
  simp [q]

theorem val_plus (a b : Dig) : val (plus a b) = val a + val b := by
  simp [plus, val]
  ring

theorem val_neg (a : Dig) : val (-a) = -val a := by
  simp [val]
  ring

theorem val_times (x y : Dig) : val (times x y) = val x * val y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [times, val]
  push_cast
  linear_combination -((b:ℂ)*h+c*g+d*f+((c:ℂ)*h+d*g)*positive 8+
    (d:ℂ)*h*positive 8^2) * fourth

theorem val_bar (x : Dig) : val (bar x) = conj (val x) := by
  have q : conj (positive 8 ^ 2) = -(positive 8 ^ 2) := by rw [square, Complex.conj_I]
  have r : conj (positive 8 ^ 3) = -positive 8 := by
    simpa using (congrArg (fun y : ℂ => -conj y) conj_root).symm
  simp only [bar, val, map_add, map_mul, q, r, conj_root, map_intCast, Int.cast_neg]
  ring

end
end BHRamification.Eighth
