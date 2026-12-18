module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.SmallNorm.FourPowers

/-!
# Real sums for two colors

The antisymmetric part of a product of two letters on a two-point
alphabet is a difference of two site functions. It disappears at
each lag by translation. A real sum of two odd-order roots forces
their product to be one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ}
  {a b c : ℂ}

theorem two_colors_real (h : ∀ x, A x = a ∨ A x = b) (t : G) :
    star (autocorrelation A t) = autocorrelation A t := by
  let f := fun x => A x * star b - b * star (A x)
  have step (x : G) :
      A x * star (A (x * t)) - star (A x * star (A (x * t))) = f x - f (x * t) := by
    simp only [f, star_mul', star_star]
    rcases h x with l | l <;> rcases h (x * t) with r | r <;> rw [l, r] <;> ring
  have same : (∑ x, f (x * t)) = ∑ x, f x := Equiv.sum_comp (Equiv.mulRight t) f
  have zero := sum_congr (s₁ := univ) rfl fun x _ => step x
  rw [sum_sub_distrib, sum_sub_distrib, same, sub_self, ← star_sum] at zero
  exact (sub_eq_zero.mp zero).symm

theorem real_pair (ho : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (real : star (a + b) = a + b) : a * b = 1 := by
  have nz : a + b ≠ 0 := by
    intro e
    have legal : AllLetters k ({a, b} : Multiset ℂ) := by
      intro z h
      simp at h
      rcases h with rfl | rfl
      exacts [ha, hb]
    have len := vanishing_length ho legal (by simpa using e)
    simp at len
  apply mul_right_cancel₀ nz
  calc
    a * b * (a + b) = a * b * star (a + b) := by rw [real]
    _ = 1 * (a + b) := by
      rw [star_add, star_eq_inv ho.pos.ne' ha, star_eq_inv ho.pos.ne' hb]
      have na := letter_ne_zero ho.pos.ne' ha
      have nb := letter_ne_zero ho.pos.ne' hb
      field_simp
      ring

theorem real_triple (ho : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
    (base : a = 1 ∨ b = 1 ∨ c = 1) (real : star (a + b + c) = a + b + c) :
    a * b * c = 1 := by
  rcases base with rfl | rfl | rfl
  · rw [one_mul]
    exact real_pair ho hb hc (by rw [star_add, star_add, star_one] at real
                                 rw [star_add]; linear_combination real)
  · rw [mul_one]
    exact real_pair ho ha hc (by rw [star_add, star_add, star_one] at real
                                 rw [star_add]; linear_combination real)
  rw [mul_one]
  exact real_pair ho ha hb (by rw [star_add, star_one] at real; linear_combination real)

end ConductorDescent.SmallNorm
