module

public import ConductorDescent.Interval.ThirdTables
import ConductorDescent.Interval.ThirdExclude113235
import ConductorDescent.Interval.ThirdExclude114235
import ConductorDescent.Interval.ThirdExclude115126
import ConductorDescent.Interval.ThirdExclude115234
import ConductorDescent.Interval.ThirdExclude116134
import ConductorDescent.Interval.ThirdExclude123124
import ConductorDescent.Interval.ThirdExclude123135
import ConductorDescent.Interval.BandReject

/-!
# Nine remaining grade shapes

The three-fibre tests exclude seven of the seventeen
nonconstant shapes, and the transmitted period excludes
one more. Each empty pool is checked separately.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits

/-- Shapes not excluded by the preliminary three-fibre tests. -/
@[expose]
def remaining : List Shape :=
  [((0,1,1), (0,1,1)), ((0,1,1), (1,1,1)), ((0,1,3), (1,3,6)),
   ((1,1,3), (1,3,6)), ((1,1,5), (1,2,5)), ((1,2,4), (1,2,4)),
   ((1,2,5), (1,2,5)), ((1,2,5), (1,2,6)), ((1,2,5), (1,3,4))]

private theorem reduction {p : Shape} (hp : p ∈ shapes)
    (nz : p ≠ ((0,0,0), (0,0,0))) (ne : pool p ≠ []) (band : p ≠ Band.shape) :
    p ∈ remaining := by
  let excluded : List Shape :=
    [((1,1,3), (2,3,5)), ((1,1,4), (2,3,5)), ((1,1,5), (1,2,6)),
     ((1,1,5), (2,3,4)), ((1,1,6), (1,3,4)), ((1,2,3), (1,2,4)),
     ((1,2,3), (1,3,5)), Band.shape]
  have step : (shapes.all fun q =>
      decide (q = ((0,0,0), (0,0,0))) || decide (q ∈ remaining ∨ q ∈ excluded)) = true := by
    unfold excluded
    decide +kernel
  have cases := List.all_eq_true.mp step _ hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, nz, false_or] at cases
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact (ne empty_113235).elim
  · exact (ne empty_114235).elim
  · exact (ne empty_115126).elim
  · exact (ne empty_115234).elim
  · exact (ne empty_116134).elim
  · exact (ne empty_123124).elim
  · exact (ne empty_123135).elim
  · exact (band rfl).elim

theorem member {p : Shape} (hp : p ∈ remaining) :
    p ∈ shapes ∧ p ≠ ((0,0,0), (0,0,0)) := by
  have step : (remaining.all fun q => decide
      (q ∈ shapes ∧ q ≠ ((0,0,0), (0,0,0)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp step _ hp)

theorem criterion {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    normalizedPairs 49 G = normalizedPairs 7 G ↔ ∀ p ∈ remaining, ¬ Occurs G p := by
  constructor
  · intro eq p hp h
    exact h.counter n (member hp).1 (member hp).2 eq
  intro all
  by_contra bad
  obtain ⟨p,hp,nz,h⟩ := counterexample n bad
  exact all p (reduction hp nz (h.nonempty n hp nz) (by rintro rfl; exact Band.reject n h)) h

end ConductorDescent.Interval.Third
