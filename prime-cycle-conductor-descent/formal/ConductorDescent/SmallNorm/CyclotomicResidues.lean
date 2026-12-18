module

public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Parameters

/-!
# Arithmetic in the integral span of the alphabet

We use membership in the additive subgroup of multiples of an
element. This keeps both the complex equality and the arithmetic
restriction on the multiplier explicit.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k : ℕ} {x y d : ℂ}

theorem span_mul (hx : x ∈ AddSubgroup.closure (roots k))
    (hy : y ∈ AddSubgroup.closure (roots k)) :
    x * y ∈ AddSubgroup.closure (roots k) := by
  induction hx using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ l r => rw [add_mul]; exact add_mem l r
  | neg _ _ h => rw [neg_mul]; exact neg_mem h
  | mem a ha =>
    induction hy using AddSubgroup.closure_induction with
    | zero => simp
    | add _ _ _ _ l r => rw [mul_add]; exact add_mem l r
    | neg _ _ h => rw [mul_neg]; exact neg_mem h
    | mem b hb => exact AddSubgroup.subset_closure (Interval.root_mul ha hb)

theorem span_star (hx : x ∈ AddSubgroup.closure (roots k)) :
    star x ∈ AddSubgroup.closure (roots k) := by
  induction hx using AddSubgroup.closure_induction with
  | mem a ha =>
    exact AddSubgroup.subset_closure (show star a ^ k = 1 by rw [← star_pow, ha, star_one])
  | zero => simp
  | add _ _ _ _ l r => rw [star_add]; exact add_mem l r
  | neg _ _ h => rw [star_neg]; exact neg_mem h

/-- Multiples with multiplier in the integral span of the letters. -/
@[expose]
noncomputable def multiples (k : ℕ) (d : ℂ) : AddSubgroup ℂ :=
  (AddSubgroup.closure (roots k)).map (AddMonoidHom.mulLeft d)

theorem multiple_iff : x ∈ multiples k d ↔ ∃ y ∈ AddSubgroup.closure (roots k), d * y = x :=
  AddSubgroup.mem_map

theorem multiple_self (k : ℕ) (d : ℂ) : d ∈ multiples k d :=
  multiple_iff.mpr ⟨1, AddSubgroup.subset_closure (one_pow _), mul_one _⟩

theorem multiple_mul (hx : x ∈ multiples k d) (hy : y ∈ AddSubgroup.closure (roots k)) :
    x * y ∈ multiples k d := by
  obtain ⟨u, hu, rfl⟩ := multiple_iff.mp hx
  exact multiple_iff.mpr ⟨_, span_mul hu hy, (mul_assoc _ _ _).symm⟩

theorem multiple_star (hx : x ∈ multiples k d) : star x ∈ multiples k (star d) := by
  obtain ⟨u, hu, rfl⟩ := multiple_iff.mp hx
  exact multiple_iff.mpr ⟨_, span_star hu, (star_mul' _ _).symm⟩

theorem multiple_factor (hx : x - y ∈ multiples k d)
    (hy : ∃ u ∈ AddSubgroup.closure (roots k), y * u = 1)
    (legal : x ∈ AddSubgroup.closure (roots k)) (prod : x * star x ∈ multiples k d) :
    star x ∈ multiples k d := by
  obtain ⟨u, hu, inv⟩ := hy
  have mem := sub_mem prod (multiple_mul hx (span_star legal))
  rw [sub_mul, sub_sub_cancel] at mem
  have h := multiple_mul mem hu
  rwa [mul_right_comm y, inv, one_mul] at h

end ConductorDescent.SmallNorm
