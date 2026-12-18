module

public import ConductorDescent.Interval.MomentColour

/-!
# First and second time moments on three fibres

The time difference from y to z is z minus y. In
characteristic three the mixed term in its square
has coefficient one.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- Time coordinate as a scalar. -/
@[expose]
def digit (y : Nine.Three) : K := time y.toAdd

/-- First time moment. -/
@[expose]
noncomputable def slope (f : Nine.Three → K) : K := ∑ y, digit y * f y

/-- Second time moment. -/
@[expose]
noncomputable def curve (f : Nine.Three → K) : K := ∑ y, digit y ^ 2 * f y

/-- One directed correlation of two colour transforms. -/
@[expose]
noncomputable def pair (f g : Nine.Three → K) (h : Nine.Three) : K :=
  ∑ y, f y * bar (g (y*h))

private theorem factored (f g k : Nine.Three → K) :
    (∑ h, k h * pair f g h) = ∑ y, ∑ z, k (y⁻¹*z) * (f y * bar (g z)) := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft y⁻¹)]
  refine sum_congr rfl fun z _ => ?_
  change k (y⁻¹*z) * (f y * bar (g (y*(y⁻¹*z)))) = _
  rw [mul_inv_cancel_left]

private theorem difference (y z : Nine.Three) : digit (y⁻¹*z) = digit z - digit y := by
  simp only [digit, toAdd_mul, toAdd_inv, add_comm (-y.toAdd), ← sub_eq_add_neg, time_sub]

theorem slope_pair (f g : Nine.Three → K) :
    slope (pair f g) = (∑ y, f y) * bar (slope g) - slope f * bar (∑ y, g y) := by
  rw [slope, factored]
  simp only [slope, map_sum, map_mul, digit, time_bar]
  simp only [sum_mul]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [show time (y⁻¹*z).toAdd = digit z - digit y from difference _ _]
  unfold digit
  ring

theorem curve_pair (f g : Nine.Three → K) :
    curve (pair f g) = (∑ y, f y) * bar (curve g) + curve f * bar (∑ y, g y) +
      slope f * bar (slope g) := by
  rw [curve, factored]
  simp only [curve, slope, map_sum, map_mul, map_pow, digit, time_bar]
  simp only [sum_mul]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [show time (y⁻¹*z).toAdd = digit z - digit y from difference _ _]
  unfold digit
  rw [sub_sq, mul_assoc (2 : K), show ∀ a b : K, a - 2*b = a+b from fun a b => by
    rw [sub_eq_add_neg, ← neg_mul, minus_two, one_mul]]
  ring

end ConductorDescent.Interval.Moment
