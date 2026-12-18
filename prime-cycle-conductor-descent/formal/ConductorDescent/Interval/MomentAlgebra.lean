module

public import ConductorDescent.Interval.MomentOrbits

/-!
# Trace and the two marked time moments

The difference of the marked moments and the trace of
one of them recover both. This uses the first moment at
grade zero and characteristic three.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- Relative trace in the quadratic extension over the field of order 27. -/
@[expose]
noncomputable def tr (x : K) : K := x + bar x

/-- Relative norm. -/
@[expose]
noncomputable def norm (x : K) : K := x * bar x

theorem mark {a b : K} (h : a + b = bar (a + b)) :
    bar (a-b) - tr b = a := by
  rw [tr, map_sub]
  rw [map_add] at h
  have z : (3 : K) = 0 := by decide +kernel
  linear_combination -h - bar b * z

theorem cancel_right {a b r : K} (h : a * r = b) (ne : a ≠ 0) : b * a⁻¹ = r := by
  rw [← h, mul_comm a, mul_assoc, Triad.mul_inv ne, mul_one]

theorem unit (i : Fin 7) : chi i * bar (chi i) = 1 := by
  rw [← chi_sub, sub_self, chi_zero]

theorem norm_unit (i : Fin 7) (x : K) : norm (chi i * x) = norm x := by
  rw [norm, map_mul, mul_mul_mul_comm, unit, one_mul, norm]

theorem grade_zero {A B : Grid} {D E : Strip} {p : Shape} (h : Diagram A B D E p) :
    first A 0 + first B 0 = bar (first A 0 + first B 0) := by
  have eq := linear_law h 0
  rw [neg_zero, show carry 0 = 1 from chi_zero, one_mul] at eq
  exact eq

/-- The conjugate shift used for grade two opposite grade five. -/
@[expose]
noncomputable def reflect (z : K) : K := chi (-1) * bar z

theorem reflect_shift (i : Fin 7) (x : K) :
    reflect (chi i * x) = chi (-i) * reflect x := by
  rw [reflect, map_mul, chi_bar, mul_left_comm, reflect]

theorem reflect_add (x y : K) : reflect (x+y) = reflect x + reflect y := by
  rw [reflect, map_add, mul_add, reflect, reflect]

theorem reflect_sub (x y : K) : reflect (x-y) = reflect x - reflect y := by
  rw [reflect, map_sub, mul_sub, reflect, reflect]

end ConductorDescent.Interval.Moment
