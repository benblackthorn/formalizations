module

public import ConductorDescent.Interval.PrismPool

/-!
# Two grades in each row

Only the two diagonal products and one product on each
of the two directed differences can be nonzero.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Counts outside the two indicated grades vanish. -/
@[expose]
def Sparse (m : Fin 7 → ℕ) : Prop := ∀ i, i ≠ 0 → i ≠ 1 → m i = 0

variable {A : Grid} {D : Strip} {m : Fin 7 → ℕ}

theorem empty (a : Frame 9 m A D) (e : Sparse m)
    {i : Fin 7} (z : i ≠ 0) (o : i ≠ 1) (y : Nine.Three) (c : Fin 7) :
    A y (join i c) = 0 := by
  have h := a.full (join i c)
  rw [grade_join, e i z o] at h
  have l : A y (join i c) ≤ ∑ t, A t (join i c) :=
    single_le_sum (f := fun t => A t (join i c)) (fun _ _ => Nat.zero_le _) (mem_univ y)
  omega

private theorem pair (a : Frame 9 m A D) (e : Sparse m) (j d : Fin 7) :
    column A d j =
      chi j (Moment.borrow 0 d) * (direct A 0 j * reverse A (0-d) j) +
      chi j (Moment.borrow 1 d) * (direct A 1 j * reverse A (1-d) j) := by
  rw [expand, ← sum_subset (subset_univ ({0,1} : Finset (Fin 7)))]
  · rw [sum_pair (by decide : (0 : Fin 7) ≠ 1)]
  intro i _ ne
  simp only [mem_insert, mem_singleton, not_or] at ne
  simp [direct, value, empty a e ne.1 ne.2]

theorem same (a : Frame 9 m A D) (e : Sparse m) (j : Fin 7) :
    column A 0 j = direct A 0 j * reverse A 0 j + direct A 1 j * reverse A 1 j := by
  rw [pair a e, show Moment.borrow 0 0 = 0 by decide, show Moment.borrow 1 0 = 0 by decide,
    chi_zero, one_mul, one_mul]
  rfl

theorem up (a : Frame 9 m A D) (e : Sparse m) (j : Fin 7) :
    column A 1 j = direct A 1 j * reverse A 0 j := by
  have z : reverse A (0-1) j = 0 := by
    simp only [reverse, dual, empty a e (by decide : (0-1 : Fin 7) ≠ 0)
      (by decide : (0-1 : Fin 7) ≠ 1), Nat.cast_zero, mul_zero, sum_const_zero]
  rw [pair a e, z, mul_zero, mul_zero, zero_add, show Moment.borrow 1 1 = 0 by decide,
    chi_zero, one_mul]
  rfl

theorem down (a : Frame 9 m A D) (e : Sparse m) (j : Fin 7) :
    chi j 1 * column A 6 j = direct A 0 j * reverse A 1 j := by
  have z : reverse A (1-6) j = 0 := by
    simp only [reverse, dual, empty a e (by decide : (1-6 : Fin 7) ≠ 0)
      (by decide : (1-6 : Fin 7) ≠ 1), Nat.cast_zero, mul_zero, sum_const_zero]
  rw [pair a e, z, mul_zero, mul_zero, add_zero, ← mul_assoc, ← chi_add,
    show 1 + Moment.borrow 0 6 = 0 by decide, chi_zero, one_mul]
  rfl

end ConductorDescent.Interval.Prism
