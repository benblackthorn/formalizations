module

public import BHP8FirstFrame
public import BHP8SecondFrame
public import Mathlib.Analysis.Complex.Basic

import BHP8AngleOrder

public section

/- Actual unit phases in the two displayed frames.
   No dense-subgroup theorem occurs in this layer. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles

/-- Complex phase with the given real and imaginary parts. -/
@[expose] def phase (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

theorem phase_read {a b : ℝ} (h : a^2+b^2=1) :
    phase a b ≠ 0 ∧ phase a b + (phase a b)⁻¹ = 2*(a:ℂ) := by
  have m : phase a b * phase a (-b) = 1 := by
    calc
      _ = (a : ℂ)^2 - (b : ℂ)^2 * (Complex.I * Complex.I) := by
        simp only [phase,Complex.ofReal_neg]
        ring
      _ = (a : ℂ)^2 + (b : ℂ)^2 := by rw [Complex.I_mul_I]; ring
      _ = 1 := by rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,h,
         Complex.ofReal_one]
  have n : phase a b ≠ 0 := by
    intro bad
    rw [bad,zero_mul] at m
    exact zero_ne_one m
  have inv : (phase a b)⁻¹ = phase a (-b) := by
    apply mul_left_cancel₀ n
    rw [m,mul_inv_cancel₀ n]
  refine ⟨n,?_⟩
  rw [inv]
  simp only [phase,Complex.ofReal_neg]
  ring

theorem first_angle :
    (-2/3 : ℝ)^2 + First.s^2 = 1 ∧
    D (-2/3) (-1/5) = First.chart.push (E (-2/3) First.s) ∧
    ∀ n : ℕ, (phase (-2/3) First.s ^ 4)^(n+1) ≠ 1 := by
  obtain ⟨ne,h⟩ := phase_read First.circle
  refine ⟨First.circle,First.letter,nontorsion_fourth ne ?_⟩
  rw [h]
  norm_num

theorem second_angle :
    (-7/9 : ℝ)^2 + Second.s^2 = 1 ∧
    A 0 (1/3) ∘ D 0 (1/3) = Second.chart.push (E (-7/9) Second.s) ∧
    ∀ n : ℕ, phase (-7/9) Second.s ^ (n+1) ≠ 1 := by
  obtain ⟨ne,h⟩ := phase_read Second.circle
  refine ⟨Second.circle,Second.product,nontorsion ne (Or.inr ?_)⟩
  rw [h]
  norm_num

end Butson.EightMoment.Rotation.Circles
