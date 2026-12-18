module

public import ConductorDescent.Interval.ThirdReduced
import ConductorDescent.Interval.ForceReject013136
import ConductorDescent.Interval.ForceReject113136
import ConductorDescent.Interval.ForceReject125126

/-!
# The six shapes still to test

The two binary shapes and four shapes with more grades
are the only possibilities after the linear tests.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- Remaining grade shapes after separation. -/
@[expose]
def cases : List Shape :=
  [((0,1,1), (0,1,1)), ((0,1,1), (1,1,1)), ((1,1,5), (1,2,5)),
   ((1,2,4), (1,2,4)), ((1,2,5), (1,2,5)), ((1,2,5), (1,3,4))]

theorem criterion {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    normalizedPairs 49 G = normalizedPairs 7 G ↔ ∀ p ∈ cases, ¬ Occurs G p := by
  rw [Third.criterion n]
  constructor
  · intro all p hp
    have sub : (cases.all fun s => decide (s ∈ remaining)) = true := by decide +kernel
    exact all p (of_decide_eq_true (List.all_eq_true.mp sub _ hp))
  intro all p hp
  have split : (remaining.all fun s =>
      decide (s ∈ cases ∨ s = ((0,1,3), (1,3,6)) ∨
        s = ((1,1,3), (1,3,6)) ∨ s = ((1,2,5), (1,2,6)))) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp split _ hp) with h | rfl | rfl | rfl
  · exact all p h
  · exact exclude_013136 n
  · exact exclude_113136 n
  exact exclude_125126 n

end ConductorDescent.Interval.Force
