module

public import ConductorDescent.Interval.WheelCheck

/-!
# The eight profiles for the two identical grade rows

Up to exchanging the two rows there are four ordered
possibilities. The first component records the populations
in grade zero.
-/

public section

namespace ConductorDescent.Interval.Wheel

universe u v

open Finset Digits Triad Moment

/-- Choices for the first row. -/
@[expose]
def firstRow (i : Bool) : Third.Row :=
  if i then ((2,2,2),(2,4,1),(1,2,4),(4,1,2)) else ((2,2,2),(4,1,2),(1,2,4),(2,4,1))

/-- Choices for the second row. -/
@[expose]
def secondRow (i : Bool) : Third.Row :=
  if i then ((2,2,2),(2,1,4),(1,4,2),(4,2,1)) else ((2,2,2),(4,2,1),(1,4,2),(2,1,4))

/-- Four possible pairs in the displayed order. -/
@[expose]
def Listed (x y : Third.Row) : Prop :=
  ∃ i j, x = firstRow i ∧ y = secondRow j

instance (x y : Third.Row) : Decidable (Listed x y) := by
  let eq : DecidableEq Third.Row := inferInstance
  unfold Listed
  infer_instance

theorem listed {x y : Third.Row} (mem : (x,y) ∈ Third.pool shape) :
    Listed x y ∨ Listed y x := by
  have all : ((Third.pool shape).all fun z =>
      decide (Listed z.1 z.2 ∨ Listed z.2 z.1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

end ConductorDescent.Interval.Wheel
