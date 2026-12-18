module

public import ConductorDescent.Interval.NineteenColumns
import Mathlib.Tactic.Ring

/-!
# Linear combinations of the integer columns

Expand an inner product by the two time indices. Orthogonality
within one family then evaluates the squared length exactly.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {I G : Type u} [Fintype I] [Fintype G]

/-- Squared Euclidean length, evaluated in the integers. -/
@[expose]
def energy (u : I → ℤ) : ℤ := ∑ p, u p ^ 2

/-- A linear combination with coefficients indexed by time. -/
@[expose]
def combine (A : G → I → ℤ) (u : G → ℤ) (p : I) : ℤ := ∑ t, u t * A t p

private theorem inner (x : I → ℤ) (A : G → I → ℤ) (u : G → ℤ) :
    (∑ p, x p * combine A u p) = ∑ t, u t * ∑ p, x p * A t p := by
  simp only [combine,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem combine_product (A B : G → I → ℤ) (u v : G → ℤ) :
    (∑ p, combine A u p * combine B v p) =
      ∑ s, u s * ∑ t, v t * ∑ p, A s p * B t p := by
  simp_rw [mul_comm (combine A u _) (combine B v _)]
  rw [inner]
  exact sum_congr rfl fun s _ => congrArg (u s * ·) (by
    simp_rw [mul_comm (combine B v _) (A s _)]
    exact inner _ _ _)

theorem orthogonal (A : G → I → ℤ) (u : G → ℤ) (c : ℤ)
    (gram : ∀ s t, (∑ p, A s p * A t p) = if s = t then c else 0) :
    energy (combine A u) = c * energy u := by
  simp only [energy,sq,combine_product,gram,mul_ite,mul_zero,sum_ite_eq,mem_univ,
    ite_true,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem square_bound (x y : I → ℤ) :
    112 * (∑ p, x p * y p) ≤ 49 * energy x + 64 * energy y := by
  simp only [energy,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have positive := sq_nonneg (7 * x p - 8 * y p)
  have expand : (7 * x p - 8 * y p) ^ 2 =
      49 * x p ^ 2 + 64 * y p ^ 2 - 112 * (x p * y p) := by ring
  rw [expand] at positive
  omega

end ConductorDescent.Interval.Nineteen
