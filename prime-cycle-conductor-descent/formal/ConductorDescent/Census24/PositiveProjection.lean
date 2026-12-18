module

public import ConductorDescent.Census24.PositiveFrequencies
public import ConductorDescent.Census24.PositiveWeights

/-!
# Projecting onto the two coefficient lists

At a fixed frequency, translate the digit coordinate to obtain
the prescribed phase. Reversing time gives both the sum and the
difference of the two projections.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Difference of the projections of opposite time columns. -/
@[expose]
def projection (F : Frame 5 4) (j : ZMod 4) (l : List ℕ) (z : ℕ × ℕ) :=
  ∑ d, ((F j d : ℤ)-F (j+2) d) * ((entry l z d.val : ℤ)-1610)

variable {z : ℕ × ℕ} {F G : Frame 5 4}

private theorem centered_at (l : List ℕ) (z : ℕ × ℕ) (d : Digit 5) :
    centered l (z.1*d+z.2) = (entry l z d.val : ℤ)-1610 := by
  have he : (z.1*d+z.2 : Digit 5) = ((z.1*d.val+z.2 : ℕ) : Digit 5) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [centered, he, ZMod.val_natCast]
  rfl

private theorem single (F : Frame 5 4) (d : Digit 5) (x y : ℤ) (b : Bool) :
    (∑ j, (F j d : ℤ) * (2 * quadrature x y (orientation b j))) =
      2 * (((F 0 d : ℤ)-F 2 d)*x +
        (if b then -(((F 1 d : ℤ)-F 3 d)*y) else ((F 1 d : ℤ)-F 3 d)*y)) := by
  rw [Grid.cyclic_sum]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  cases b
  · change (F 0 d : ℤ)*(2*x) + F 1 d*(2*y) + F 2 d*(2 * -x) + F 3 d*(2 * -y) = _
    simp only [Bool.false_eq_true, ite_false]
    ring
  change (F 0 d : ℤ)*(2*x) + F 1 d*(2 * -y) + F 2 d*(2 * -x) + F 3 d*(2*y) = _
  simp only [ite_true]
  ring

private theorem both (F : Frame 5 4) (z : ℕ × ℕ) (b : Bool) :
    (∑ t : Plane, row F t *
      (2 * quadrature ((entry real z t.2.val : ℤ)-1610)
        ((entry imag z t.2.val : ℤ)-1610) (orientation b t.1))) =
      2 * (projection F 0 real z +
        (if b then -projection F 1 imag z else projection F 1 imag z)) := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [row, single, ← mul_sum, sum_add_distrib]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, sum_neg_distrib] <;> rfl

theorem projection_bound (h : Linked F G) (hz : z ∈ directions) (b : Bool) :
    (2 * (projection F 0 real z +
      (if b then -projection F 1 imag z else projection F 1 imag z))) ^ 2 ≤ 50 * 3220^2 := by
  obtain ⟨u,hu⟩ := direction_unit hz
  let e := frequency u b
  let p : Plane := (0,z.2)
  have hh := lag_bound h (frequency_balanced u b) (e.symm p)
  rw [frequency_zero] at hh
  rw [← both]
  apply le_of_eq_of_le _ hh
  congr 1
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨j,d⟩ := t
  rw [frequency_auto, frequency_add, show frequency u b (e.symm p) = p from e.apply_symm_apply _,
    frequency_at, hu]
  change _ = row F (j,d) * auto wave (orientation b j+0,z.1*d+z.2)
  rw [add_zero, wave_auto, centered_at, centered_at]

private theorem integer_bound {n : ℤ} (h : (2*n)^2 ≤ 50 * 3220^2) : |n| ≤ 11384 := by
  by_contra hn
  have hl : (2*11385 : ℤ) ≤ |2*n| := by
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    omega
  have hh := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2*11385) hl
  rw [← sq, ← sq, sq_abs] at hh
  exact (by decide : ¬ (2*11385 : ℤ)^2 ≤ 50*3220^2) (hh.trans h)

theorem positivity (h : Linked F G) (hz : z ∈ directions) :
    |projection F 0 real z| + |projection F 1 imag z| ≤ 11384 := by
  have hp := integer_bound (projection_bound h hz false)
  have hm := integer_bound (projection_bound h hz true)
  simp only [Bool.false_eq_true, ite_true, ite_false, abs_eq_max_neg] at hp hm ⊢
  omega

end ConductorDescent.Pentagon.Positive
