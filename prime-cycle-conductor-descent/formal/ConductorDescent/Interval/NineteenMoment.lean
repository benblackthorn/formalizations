module

public import ConductorDescent.Interval.NineteenOverlap
import Mathlib.Tactic.Ring

/-!
# The squared length of the squared signed row

Ignoring collisions, the identity and the two kinds of products
contribute sixteen, four and sixteen. A collision subtracts four.
At most two collisions are possible.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [CommGroup G] {Y : G → ℤ} {a b c s t : G}

private theorem integral (m : ℤ) : m ≤ m ^ 2 := by
  have pos : 0 ≤ m * (m-1) := by
    rcases le_or_gt m 0 with lo | hi
    · exact mul_nonneg_of_nonpos_of_nonpos lo (by omega)
    exact mul_nonneg hi.le (by omega)
  rw [mul_sub,mul_one,← sq] at pos
  omega

private theorem lower (u d c : ℤ) (pos : 0 ≤ u * d) (off : u * c = 0) :
    16 * u + d + 4 * c - 4 * (d*c) ≤ (4*u + d - 2*c) ^ 2 := by
  have expansion : (4*u + d - 2*c) ^ 2 =
      16*u^2 + d^2 + 4*c^2 + 8*(u*d) - 16*(u*c) - 4*(d*c) := by ring
  rw [expansion]
  have := integral u
  have := integral d
  have := integral c
  omega

namespace Four

variable (P : Four Y a b)
include P

theorem overlap : ∑ t, doubled a b t * crossed a b t ≤ 2 := by
  simp only [doubled,add_mul,sum_add_distrib,sample_both,crossed_flip]
  have := P.apart
  have := P.distinct (a^2)
  have := P.distinct (b^2)
  omega

private theorem contribution (t : G) :
    16 * pulse 1 t + doubled a b t + 4 * crossed a b t -
      4 * (doubled a b t * crossed a b t) ≤ (action Y Y t) ^ 2 := by
  rw [P.square]
  apply lower
  · have pos (x : G) : 0 ≤ pulse x t := by unfold pulse; split <;> decide
    unfold doubled both
    exact mul_nonneg (pos _) (add_nonneg (add_nonneg (pos _) (pos _))
      (add_nonneg (pos _) (pos _)))
  by_cases eq : t = 1
  · rw [eq,P.off,mul_zero]
  rw [pulse,ite_eq_right eq,zero_mul]

theorem moment : 28 ≤ energy (action Y Y) := by
  have left : ∑ t, doubled a b t = 4 := by
    simp only [doubled,sum_add_distrib,both_sum]
    rfl
  have right : ∑ t, crossed a b t = 4 := by
    simp only [crossed,sum_add_distrib,both_sum]
    rfl
  have high := sum_le_sum (s := univ) (fun t _ => P.contribution t)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,left,right,pulse_sum] at high
  have := P.overlap
  unfold energy
  omega

theorem impossible (bound : Bounded Y) : False := by
  have := P.moment
  have low := bound Y
  rw [P.mass] at low
  omega

end Four

end ConductorDescent.Interval.Nineteen
