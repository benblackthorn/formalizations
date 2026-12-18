module

public import ConductorDescent.Interval.EchoSpec
import ConductorDescent.Interval.EchoFold

/-!
# Two equal colour counts

At a nonzero colour of grade zero the correction
vanishes. The same projected multiplicity therefore
serves for both tested colours.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

variable {A B : Grid} {D E : Strip}

private theorem read (a : Frame 9 (counts shape.1 1) A D) (d : Fin 7) :
    mass A (Multiplicative.ofAdd 1) (join 0 d) =
      row d (first A 0) (first A 1) (first A 2) (first A 5) := by
  rw [full, ← total_eq, Digits.total]
  rw [single (i := 0) a (by decide), single (i := 1) a (by decide),
    single (i := 2) a (by decide), single (i := 5) a (by decide),
    missing (i := 3) a (by decide), missing (i := 4) a (by decide),
    missing (i := 6) a (by decide)]
  simp [row, add_assoc]

theorem same (h : Diagram A B D E shape) (x : first B 1 = -first A 1) :
    count 1 (first A 0) (first B 0) (first A 1) (first A 2) (first B 2)
      (first A 5) (first B 5) =
    count 5 (first A 0) (first B 0) (first A 1) (first A 2) (first B 2)
      (first A 5) (first B 5) := by
  obtain ⟨m,w,_⟩ := h.projected
  have eq (d : Fin 7) (ne : join 0 d ≠ 0) :
      count d (first A 0) (first B 0) (first A 1) (first A 2) (first B 2)
        (first A 5) (first B 5) = m (Multiplicative.ofAdd 1) 0 := by
    have e := w (Multiplicative.ofAdd 1) (join 0 d)
    rw [read h.left, read h.right, x] at e
    simpa only [count, ne, and_false, ite_false, add_zero, grade_join] using e
  exact (eq 1 (by decide)).trans (eq 5 (by decide)).symm

end ConductorDescent.Interval.Echo
