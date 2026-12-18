module

public import ConductorDescent.Interval.DigitsDiagram

/-!
# Interchanging rows with equal grade multisets

Every condition on the quotient diagram is symmetric
after the two directed lower bounds are interchanged.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits

theorem swap {A B : Grid} {D E : Strip} {p : Digits.Triple}
    (h : Diagram A B D E (p,p)) : Diagram B A E D (p,p) := by
  refine ⟨h.right,h.left,?_,?_,h.timed.swap,h.other,h.lower⟩
  · obtain ⟨m,l,r⟩ := h.projected
    refine ⟨m,fun y j => ?_, fun y d => ?_⟩
    · rw [add_comm (mass B y j), l]
    rw [add_comm (mass E y d), r]
  intro y
  simpa only [add_comm (mass E y _)] using h.weighted y

end ConductorDescent.Interval.Moment
