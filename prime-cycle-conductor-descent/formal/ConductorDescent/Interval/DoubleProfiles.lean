module

public import ConductorDescent.Interval.DoubleSpec
public import ConductorDescent.Interval.ThirdTables

/-!
# The sixteen profiles of the two rows

The first row has six possible population tables after
choosing an origin. The second row has two or four
possibilities for each.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

/-- The two or four right-hand partners of each surviving first row. -/
@[expose]
def profiles : List (Third.Row × List Third.Row) :=
  [(((0,1,5),(0,0,0),(5,6,3),(4,2,1)),
     [((2,2,2),(2,4,1),(1,2,4),(4,1,2)),((2,2,2),(4,2,1),(1,4,2),(2,1,4))]),
   (((0,1,5),(0,0,0),(8,4,2),(1,4,2)),
     [((2,2,2),(2,4,1),(1,2,4),(4,1,2)),((2,2,2),(4,2,1),(1,4,2),(2,1,4))]),
   (((0,5,1),(0,0,0),(5,3,6),(4,1,2)),
     [((2,2,2),(2,1,4),(1,4,2),(4,2,1)),((2,2,2),(4,1,2),(1,2,4),(2,4,1))]),
   (((0,5,1),(0,0,0),(8,2,4),(1,2,4)),
     [((2,2,2),(2,1,4),(1,4,2),(4,2,1)),((2,2,2),(4,1,2),(1,2,4),(2,4,1))]),
   (((2,2,2),(0,0,0),(3,5,6),(4,2,1)),
     [((2,2,2),(2,1,4),(1,4,2),(4,2,1)),((2,2,2),(2,4,1),(1,2,4),(4,1,2)),
      ((2,2,2),(4,1,2),(1,2,4),(2,4,1)),((2,2,2),(4,2,1),(1,4,2),(2,1,4))]),
   (((2,2,2),(0,0,0),(3,6,5),(4,1,2)),
     [((2,2,2),(2,1,4),(1,4,2),(4,2,1)),((2,2,2),(2,4,1),(1,2,4),(4,1,2)),
      ((2,2,2),(4,1,2),(1,2,4),(2,4,1)),((2,2,2),(4,2,1),(1,4,2),(2,1,4))])]

theorem listed {x y : Third.Row} (mem : (x,y) ∈ Third.pool shape) :
    ∃ ys, (x,ys) ∈ profiles ∧ y ∈ ys := by
  let eq : DecidableEq Third.Row := inferInstance
  have all : ((Third.pool shape).all fun z =>
      profiles.any fun p => decide (z.1 = p.1 ∧ z.2 ∈ p.2)) = true := by
    decide +kernel
  obtain ⟨⟨a,b⟩,h,v⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _ mem)
  obtain ⟨rfl,k⟩ : x = a ∧ y ∈ b := of_decide_eq_true v
  exact ⟨b,h,k⟩

end ConductorDescent.Interval.Double
