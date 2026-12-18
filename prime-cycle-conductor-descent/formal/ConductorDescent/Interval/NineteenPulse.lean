module

public import ConductorDescent.Interval.HeightSets
public import ConductorDescent.Interval.NineteenBounded
public import ConductorDescent.Interval.NineteenSignSum

/-!
# Bounding the number of nonzero signs

The bound applied to a single site gives squared length at
most six. The balance condition then permits at most three
entries of either sign.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {Y : G → ℤ} {a b c s t : G}

/-- The indicator of a single time. -/
@[expose]
noncomputable def pulse (a x : G) : ℤ := if x = a then 1 else 0

omit [Group G] in
theorem pulse_sum (a : G) : ∑ x, pulse a x = 1 := by
  simp [pulse]

omit [Group G] in
theorem sample (a : G) (v : G → ℤ) : ∑ x, pulse a x * v x = v a := by
  simp [pulse]

omit [Group G] in
theorem norm_one (a : G) : energy (pulse a) = 1 := by
  simp [energy,sq,pulse]

omit [Group G] in
theorem on_side {j : ℤ} : t ∈ heightSet Y j ↔ Y t = j := by
  simp [heightSet]

namespace Signed

variable (h : Signed Y)
include h

theorem short (bound : Bounded Y) : energy Y ≤ 6 := by
  have eq : action Y (pulse 1) = Y := by
    funext s
    rw [action,sample,mul_one,h.symmetric]
  have := bound (pulse 1)
  rw [eq,norm_one] at this
  omega

theorem half {j : ℤ} (sign : j = 1 ∨ j = -1) :
    2 * ((heightSet Y j).card : ℤ) = energy Y := by
  have point (t : G) :
      2 * (if Y t = j then (1 : ℤ) else 0) = Y t ^ 2 + j * Y t := by
    rcases sign with rfl | rfl <;> rcases h.values t with eq | eq | eq <;> norm_num [eq]
  have sum := sum_congr (s₁ := univ) rfl (fun t _ => point t)
  rw [← mul_sum,sum_add_distrib,← mul_sum,h.sum,mul_zero,add_zero] at sum
  simpa only [heightSet,energy,sum_boole] using sum

theorem order (ne : t ≠ 1) : orderOf t = 19 := by
  have prime : (Fintype.card G).Prime := by rw [h.size]; decide
  have eq := ((Nat.dvd_prime prime).mp (orderOf_dvd_card (x := t))).resolve_left
    (fun eq => ne (orderOf_eq_one_iff.mp eq))
  exact eq.trans h.size

theorem distinct (ne : t ≠ 1) : t ≠ t⁻¹ := by
  intro same
  have sq : t ^ 2 = 1 := (pow_two t).trans ((congrArg (t * ·) same).trans (mul_inv_cancel t))
  have dv := orderOf_dvd_of_pow_eq_one sq
  rw [h.order ne] at dv
  exact (by decide : ¬ 19 ∣ 2) dv

end Signed

end ConductorDescent.Interval.Nineteen
