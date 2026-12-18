module

public import ConductorDescent.Interval.LabelsShapes

/-!
# A common two-colouring of two triangles

In the progression case one short edge would have to be twice
the other and conversely, up to sign. That would require torsion
of order three or five.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k : ℕ} {x y : Label k} {a b : Fin 2 → Label k}

theorem shorter (lo : 5 ≤ k.minFac) (nz : x ≠ 0) : Separate x (x + x) := by
  constructor
  · intro e
    exact nz (add_left_cancel (by simpa using e.symm : x + x = x + 0))
  intro e
  apply nz
  apply small_multiple (m := 3) (by decide) (by omega)
  calc
    _ = x + (x + x) := by abel
    _ = 0 := eq_neg_iff_add_eq_zero.mp e

private theorem separate (lo : 7 ≤ k.minFac) (nz : x ≠ 0) (u : x = y + y ∨ x = -(y + y)) :
    Separate y (x + x) := by
  have bad : x ≠ x + x + (x + x) := by
    intro e
    apply nz
    apply small_multiple (m := 3) (by decide) (by omega)
    calc
      _ = (x + x + (x + x)) - x := by abel
      _ = 0 := sub_eq_zero.mpr e.symm
  have other : x ≠ -(x + x + (x + x)) := by
    intro e
    apply nz
    apply small_multiple (m := 5) (by decide) (by omega)
    calc
      _ = x + (x + x + (x + x)) := by abel
      _ = 0 := eq_neg_iff_add_eq_zero.mp e
  constructor <;> intro e <;> rw [e] at u
  · exact u.elim bad other
  rw [← neg_add, neg_neg] at u
  exact u.elim other bad

/-- If the least prime divisor of k is at least seven and the first label
list is nonconstant, some two-colouring respects both lists and is active. -/
theorem colour (lo : 7 ≤ k.minFac) (nz : ∃ i, a i ≠ 0) (b : Fin 2 → Label k) :
    ∃ f, Accepts a f ∧ Accepts b f ∧ (Active a f ∨ Active b f) := by
  by_cases h : Simple a
  · obtain ⟨f, l, r, active⟩ := simple_cut h b
    exact ⟨f, l, r, .inl active⟩
  by_cases h' : Simple b
  · obtain ⟨f, r, l, active⟩ := simple_cut h' a
    exact ⟨f, l, r, .inr active⟩
  obtain ⟨x, nx, ax, tx⟩ := stepped nz h
  have sx := pick_symmetric nx
  have lx := accepts sx (tx _ sx (shorter (by omega) nx).off)
  by_cases left : ∃ i, b i ≠ 0
  · obtain ⟨y, ny, ay, ty⟩ := stepped left h'
    by_cases sep : Separate x (y + y)
    · exact ⟨pick x, lx, accepts sx (ty _ sx sep.off), .inl ax⟩
    have sy := pick_symmetric ny
    have sep' := separate (y := y) lo nx (not_and_or.mp sep |>.imp not_not.mp not_not.mp)
    exact ⟨pick y, accepts sy (tx _ sy sep'.off), accepts sy (ty _ sy (shorter (by omega) ny).off),
      .inr ay⟩
  push Not at left
  exact ⟨pick x, lx, accepts sx (by simp [Triangle, left, sx.1]), .inl ax⟩

end ConductorDescent.Interval.Labels
