module

public import ConductorDescent.Interval.ShapeCommon
import ConductorDescent.Interval.ShapeAligned

/-!
# Reduction to five arrangements of paired labels

In the repeated case put the partner of the last slot last in the
opposite row and match its sign. Each remaining pair is equal or
opposite. A row exchange puts any equal pair first.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {a b : Fin 3 → Label k}

private theorem common (h : Failure p q a b) (same : Same (a 0) (a 1))
    (shared : b 2 = a 2) : Arranged k p q := by
  have three := across_three h.paired same shared
  have other := remaining h.paired same shared
  rw [row_eq a, row_eq b, shared] at h
  rcases same.symm with e | e <;> rcases other.symm with g | g <;> rw [e, g] at h
  · exact ⟨.repeated, _, _, _, three, h⟩
  · exact ⟨.mixed, _, _, _, three, h⟩
  · exact ⟨.mixed, _, _, _, three.exchange, h.swap⟩
  exact ⟨.opposite, _, _, _, three, h⟩

private theorem duplicate (h : Failure p q a b) (same : Same (a 0) (a 1)) :
    Arranged k p q := by
  obtain ⟨i, eq⟩ := third_across h.paired same
  rcases eq with e | e
  · exact common (h.turn_right (Equiv.swap 2 i) false) same (by simp [turn, e])
  exact common (h.turn_right (Equiv.swap 2 i) true) same (by simp [turn, e])

theorem arrange (h : Failure p q a b) : Arranged k p q := by
  by_cases ok : Simple a
  · exact distinct h ok
  unfold Simple at ok
  push Not at ok
  obtain ⟨i, j, same, ne⟩ := ok
  obtain ⟨σ, one, two⟩ := pick ne
  exact duplicate (h.turn_left σ false) (by simpa [turn, one, two])

end ConductorDescent.Interval.Shape
