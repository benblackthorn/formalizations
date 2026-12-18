module

public import ConductorDescent.Interval.DigitsColumns

/-!
# Capacity at one lift of a quotient lag

A lift sends one fibre bijectively onto another. Two fixed labels
therefore contribute at most the smaller of their multiplicities.
-/

public section

namespace ConductorDescent.Interval.Even

open Digits Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {H : Type v} [Group H] [Fintype H]
  {E : Type} [AddCommGroup E] [DecidableEq E] [Fintype E]

/-- Sum the bounds on individual rectangles at one quotient lag. -/
@[expose]
def cap (x : H → E → ℕ) (h : H) (d : E) : ℕ :=
  ∑ j, ∑ y, min (x y j) (x (y*h) (j-d))

theorem column_le (π : G →* H) (a : G → E) (t : G) (d : E) :
    column a t d ≤ cap (table π a) (π t) d := by
  rw [column_cuts,cap]
  refine sum_le_sum fun j _ => ?_
  let S := (sites a j).filter fun x => x * t ∈ sites a (j-d)
  change S.card ≤ _
  rw [← sum_population π S]
  refine sum_le_sum fun y _ => le_min ?_ ?_
  · exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  unfold population table
  refine card_le_card_of_injOn (· * t) ?_ ?_
  · intro x hx
    obtain ⟨g,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp g).2,by rw [map_mul,k]⟩
  exact fun x _ y _ h => mul_right_cancel h

end ConductorDescent.Interval.Even
