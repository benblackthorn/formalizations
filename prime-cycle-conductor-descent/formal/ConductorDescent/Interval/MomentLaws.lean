module

public import ConductorDescent.Interval.MomentCancel

/-!
# The two moment identities

Each nonzero term in the zeroth time moment comes from
the missing mark. In the second time moment the remaining
term is a convolution of the first moments.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- First moment in one grade. -/
@[expose]
noncomputable def first (A : Grid) (i : Fin 7) : K := slope (colour A i)

/-- Second moment in one grade. -/
@[expose]
noncomputable def second (A : Grid) (i : Fin 7) : K := curve (colour A i)

/-- Character value of the borrow at source grade zero. -/
@[expose]
def carry (d : Fin 7) : K := chi (borrow 0 d)

/-- The mixed term in a single projected column. -/
@[expose]
noncomputable def product (f : Fin 7 → K) (d : Fin 7) : K :=
  ∑ i, chi (borrow i d) * (f i * bar (f (i-d)))

variable {A B : Grid} {D E : Strip} {p : Shape} {m : Fin 7 → ℕ}

private theorem weight (A : Grid) (d : Fin 7) (w : Nine.Three → K) :
    (∑ y, w y * column A y d) =
      ∑ i, chi (borrow i d) * ∑ y, w y * pair (colour A i) (colour A (i-d)) y := by
  simp only [expand, pair, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem left (a : Frame 9 m A D) (f : Fin 7 → K) (d : Fin 7) :
    (∑ i, chi (borrow i d) * ((∑ y, colour A i y) * bar (f (i-d)))) =
      -(carry d * bar (f (-d))) := by
  simp [total a, ite_mul, mul_ite, carry]

private theorem right (a : Frame 9 m A D) (f : Fin 7 → K) (d : Fin 7) :
    (∑ i, chi (borrow i d) * (f i * bar (∑ y, colour A (i-d) y))) = -f d := by
  simp [total a, sub_eq_zero, apply_ite bar, mul_ite, borrow, chi_zero]

private theorem linear (a : Frame 9 m A D) (d : Fin 7) :
    (∑ y, digit y * column A y d) = first A d - carry d * bar (first A (-d)) := by
  rw [weight]
  have h (i : Fin 7) :
      (∑ y, digit y * pair (colour A i) (colour A (i-d)) y) =
        (∑ y, colour A i y) * bar (first A (i-d)) -
        first A i * bar (∑ y, colour A (i-d) y) :=
    slope_pair (colour A i) (colour A (i-d))
  simp only [h, mul_sub, sum_sub_distrib, left a (first A), right a (first A)]
  ring

private theorem quadratic (a : Frame 9 m A D) (d : Fin 7) :
    (∑ y, digit y ^ 2 * column A y d) =
      product (first A) d - second A d - carry d * bar (second A (-d)) := by
  rw [weight]
  have h (i : Fin 7) :
      (∑ y, digit y ^ 2 * pair (colour A i) (colour A (i-d)) y) =
        (∑ y, colour A i y) * bar (second A (i-d)) +
        second A i * bar (∑ y, colour A (i-d) y) + first A i * bar (first A (i-d)) :=
    curve_pair (colour A i) (colour A (i-d))
  simp only [h, mul_add, sum_add_distrib, left a (second A), right a (second A), product]
  ring

theorem linear_law (h : Diagram A B D E p) (d : Fin 7) :
    first A d + first B d = carry d * bar (first A (-d) + first B (-d)) := by
  have eq := vanishes h d digit time_zero
  rw [linear h.left, linear h.right, sub_add_sub_comm, sub_eq_zero,
    ← mul_add, ← map_add] at eq
  exact eq

theorem square_law (h : Diagram A B D E p) (d : Fin 7) :
    second A d + second B d + carry d * bar (second A (-d) + second B (-d)) =
      product (first A) d + product (first B) d := by
  have eq := vanishes h d (fun y => digit y ^ 2) (by rw [show digit 1 = 0 from time_zero]; simp)
  rw [quadratic h.left, quadratic h.right, sub_add_sub_comm, sub_add_sub_comm,
    sub_sub, sub_eq_zero, ← mul_add, ← map_add] at eq
  exact eq.symm

end ConductorDescent.Interval.Moment
