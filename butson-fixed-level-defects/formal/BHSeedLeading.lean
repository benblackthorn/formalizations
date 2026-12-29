module

public import BHSeedExact

public section
noncomputable section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

theorem seventh : positive 8 ^ 7 = -(positive 8 ^ 3) := by
  rw [show 7 = 4 + 3 by rfl, pow_add, fourth, neg_one_mul]

theorem root_sum : (Real.sqrt 2 : ℂ) * (1 + Complex.I) = 2 * positive 8 := by
  rw [← root_value, ← square]
  linear_combination -(positive 8) * fourth

theorem root_diff : (1 - Complex.I) * (Real.sqrt 2 : ℂ) = -2 * positive 8 ^ 3 := by
  rw [← root_value, ← square]
  linear_combination positive 8 * fourth

theorem horizontalLeading :
    c6 z0 = 16 * (1 - Complex.I) * (2 - (Real.sqrt 2 : ℂ)) := by
  have h := c6H.1
  simp only [move_zero] at h
  rw [h]
  norm_num [val, square]
  linear_combination 16 * root_diff

theorem verticalLeading :
    c6 (tr z0) = 16 * (1 - Complex.I) * (Real.sqrt 2 : ℂ) := by
  rw [show c6 (tr z0) = _ from c6V.1, mul_assoc, root_diff]
  norm_num [val]
  ring

theorem horizontalDelta : delta z0 = 2 + 2 * (Real.sqrt 2 : ℂ) := by
  have h := deltaH.1
  simp only [move_zero] at h
  rw [h]
  norm_num [← root_value, val]
  ring

theorem verticalDelta : delta (tr z0) = 2 := by
  rw [show delta (tr z0) = _ from deltaV.1]
  norm_num [val]

theorem quad_nonzero (a b : ℤ) (h : a ^ 2 - 2 * b ^ 2 ≠ 0) :
    (a : ℂ) + b * (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro e
  have c : (a : ℂ) ^ 2 - 2 * (b : ℂ) ^ 2 = 0 := by
    linear_combination ((a:ℂ) - b * (Real.sqrt 2 : ℂ)) * e + (b : ℂ)^2 * sqrt_square
  exact h (by exact_mod_cast c)

theorem leading_guards : delta z0 ≠ 0 ∧ delta (tr z0) ≠ 0 ∧ c6 z0 ≠ 0 ∧ c6 (tr z0) ≠ 0 := by
  have q := quad_nonzero 2 2 (by norm_num)
  have l := quad_nonzero 2 (-1) (by norm_num)
  have k : 1 - Complex.I ≠ 0 := by
    intro p
    have h := congrArg Complex.re p
    norm_num at h
  norm_num at q l
  rw [horizontalDelta, verticalDelta, horizontalLeading, verticalLeading]
  exact ⟨q, by norm_num, mul_ne_zero (mul_ne_zero (by norm_num) k) (by
    simpa only [sub_eq_add_neg] using l), mul_ne_zero (mul_ne_zero (by norm_num) k) (by norm_num)⟩

theorem normal_nonzero : 1 + s z0 * conj (s z0) ≠ 0 ∧
    1 + s (tr z0) * conj (s (tr z0)) ≠ 0 := by
  have u := normalH.1
  simp only [move_zero] at u
  rw [u, show 1 + s (tr z0) * conj (s (tr z0)) = _ from normalV.1]
  have h := combine 4 (-2)
  have z := quad_nonzero 4 (-2) (by norm_num)
  norm_num at h z
  rw [h]
  exact ⟨z, by norm_num [val]⟩

end BHRamification.Eighth
end
