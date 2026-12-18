module

public import ConductorDescent.Interval.EchoHits

/-!
# Reading a first moment as a seven-letter word

The absolute trace recovers the difference of two time
digits. In a missing slot the time sum is zero.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- The time sum of the entries of grade i and colour c. -/
@[expose]
noncomputable def position (A : Grid) (i c : Fin 7) : Fin 3 :=
  angle fun y => A y (join i c)

private def embed : Fin 3 →+ K where
  toFun := time
  map_zero' := time_zero
  map_add' := by decide +kernel

private theorem from_angle (f : Nine.Three → ℕ) :
    time (angle f) = ∑ y, (f y : K) * digit y := by
  change embed (∑ y, f y • y.toAdd) = _
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  rfl

theorem expressed (A : Grid) (i : Fin 7) :
    first A i = ∑ c, chi c * time (position A i c) := by
  simp only [Moment.first, slope, colour, mul_sum, position, from_angle]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The population of one directed rectangle inside a grade. -/
@[expose]
noncomputable def copies (f g : Nine.Three → ℕ) : ℕ :=
  ∑ y, f y * g (y * Multiplicative.ofAdd 1)

theorem one {f g : Nine.Three → ℕ} (a : ∑ y, f y = 1) (b : ∑ y, g y = 1) :
    copies f g = if time (angle g) - time (angle f) = 1 then 1 else 0 := by
  rw [copies, Nine.three_sum]
  simp only [angle_one a, angle_one b]
  generalize angle f = i
  generalize angle g = j
  fin_cases i <;> fin_cases j <;> decide +kernel

end ConductorDescent.Interval.Echo
