module

public import ConductorDescent.NineMotion.Middle.Pairing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Weighted inequalities for a box of possible profiles

A nonnegative combination of the fourteen tests is still necessary.
Subtracting a constant from the coefficients of all coordinates
allows the known bounds on their sum to be used as well.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset

/-- Integer coordinates indexed by the nonnegative integers. -/
abbrev Vector := ℕ → ℤ

/-- The symmetric coefficients shifted to nonnegative integers. -/
@[expose] def shifted (v : Weights) (i : ℕ) : ℤ := evenPart v i + 4

/-- Minimum contribution required by the skew part. -/
@[expose] def cost (v : Weights) (j : ℕ) : ℤ := |skewed v (lag j)|

/-- The coefficient of one coordinate in a weighted test. -/
@[expose] def rate (f : Vector) (i : ℕ) : ℤ :=
  ∑ j ∈ range 14, f j * sym (lag j) i

/-- The upper bound on the contribution from a constant coefficient. -/
@[expose] def constant (c : ℤ) := if 0 ≤ c then 60*c else 45*c

variable {m c : ℤ} {v : Weights} {f a b : Vector}

theorem shifted_nonneg (h : Conditions m v) (i : ℕ) : 0 ≤ shifted v i := by
  have := h.lower (lag i)
  have := h.lower (-lag i)
  have := h.total
  unfold inventory at this
  rw [shifted, evenPart]
  omega

theorem shifted_sum (h : Conditions m v) :
    45 ≤ ∑ i ∈ range 14, shifted v i ∧ (∑ i ∈ range 14, shifted v i) ≤ 60 := by
  have he := h.total
  rw [paired, h.at_zero] at he
  unfold inventory at he
  simp only [shifted, evenPart, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_ofNat] at he ⊢
  omega

private theorem each (h : Conditions m v) {j : ℕ} (hj : j < 14) :
    cost v j - 10120 ≤ ∑ i ∈ range 14, shifted v i * sym (lag j) i := by
  have hh := dominance h (lag_ne hj)
  rw [symmetric] at hh
  simp only [cost, shifted, add_mul, sum_add_distrib, ← mul_sum, sum_sym (lag_ne hj)]
  omega

theorem weighted (h : Conditions m v) (hf : ∀ j < 14, 0 ≤ f j) :
    (∑ j ∈ range 14, f j * (cost v j - 10120)) ≤
    ∑ i ∈ range 14, shifted v i * rate f i := by
  refine le_trans (sum_le_sum (s := range 14) fun j hj =>
    mul_le_mul_of_nonneg_left (each h (mem_range.mp hj)) (hf j (mem_range.mp hj))) ?_
  simp only [mul_sum, rate]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private theorem offset (h : Conditions m v) (c : ℤ) :
    (∑ i ∈ range 14, c * shifted v i) ≤ constant c := by
  rw [← mul_sum, constant, mul_comm]
  split
  · exact mul_le_mul_of_nonneg_right (shifted_sum h).2 ‹_›
  exact mul_le_mul_of_nonpos_right (shifted_sum h).1 (le_of_not_ge ‹_›)

theorem box (h : Conditions m v) (hf : ∀ j < 14, 0 ≤ f j)
    (ha : ∀ i < 14, a i ≤ shifted v i) (hb : ∀ i < 14, shifted v i ≤ b i) (c : ℤ) :
    (∑ j ∈ range 14, f j * (cost v j - 10120)) ≤ constant c +
      ∑ i ∈ range 14, (rate f i - c) * (if c ≤ rate f i then b i else a i) := by
  refine (weighted h hf).trans ?_
  refine le_trans ?_ (add_le_add_left (offset h c) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [show shifted v i * rate f i = c * shifted v i + (rate f i - c) * shifted v i by ring]
  refine add_le_add_right ?_ _
  split
  · exact mul_le_mul_of_nonneg_left (hb _ (mem_range.mp hi)) (sub_nonneg.mpr ‹_›)
  exact mul_le_mul_of_nonpos_left (ha _ (mem_range.mp hi)) (sub_nonpos.mpr (le_of_not_ge ‹_›))

end ConductorDescent.NineMotion.Middle
