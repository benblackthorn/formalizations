module

public import ConductorDescent.Interval.EchoSpec
public import ConductorDescent.Interval.ThirdPool

/-!
# The nine unordered pairs of profiles for 0125

After a possible exchange of the two rows every
projected pair is in this list.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- Candidate population pairs for the grade row 0125 on both sides. -/
@[expose]
def profiles : List (Third.Row × Third.Row) :=
  [(((2,2,2),(3,4,0),(2,2,3),(2,1,4)), ((2,2,2),(3,0,4),(2,3,2),(2,4,1))),
   (((2,2,2),(3,4,0),(2,2,3),(2,1,4)), ((2,2,2),(4,3,0),(2,2,3),(1,2,4))),
   (((2,2,2),(4,0,3),(2,3,2),(1,4,2)), ((2,2,2),(3,0,4),(2,3,2),(2,4,1))),
   (((2,2,2),(4,0,3),(2,3,2),(1,4,2)), ((2,2,2),(4,3,0),(2,2,3),(1,2,4))),
   (((2,2,2),(3,2,2),(0,4,3),(4,1,2)), ((2,2,2),(3,2,2),(0,3,4),(4,2,1))),
   (((2,2,2),(2,4,1),(1,2,4),(4,1,2)), ((2,2,2),(2,1,4),(1,4,2),(4,2,1))),
   (((2,2,2),(2,4,1),(1,2,4),(4,1,2)), ((2,2,2),(4,2,1),(1,4,2),(2,1,4))),
   (((2,2,2),(4,1,2),(1,2,4),(2,4,1)), ((2,2,2),(2,1,4),(1,4,2),(4,2,1))),
   (((2,2,2),(4,1,2),(1,2,4),(2,4,1)), ((2,2,2),(4,2,1),(1,4,2),(2,1,4)))]

theorem listed {x y : Third.Row} (mem : (x,y) ∈ Third.pool shape) :
    (x,y) ∈ profiles ∨ (y,x) ∈ profiles := by
  let eq : DecidableEq Third.Row := inferInstance
  have all : ((Third.pool shape).all fun z =>
      profiles.any fun p => decide (z.1 = p.1 ∧ z.2 = p.2 ∨ z.2 = p.1 ∧ z.1 = p.2)) =
        true := by decide +kernel
  obtain ⟨⟨a,b⟩,m,p⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _ mem)
  have eq : x = a ∧ y = b ∨ y = a ∧ x = b := of_decide_eq_true p
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl m
  exact .inr m

end ConductorDescent.Interval.Echo
