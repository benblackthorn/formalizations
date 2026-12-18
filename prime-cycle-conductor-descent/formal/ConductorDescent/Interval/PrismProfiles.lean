module

public import ConductorDescent.Interval.ThirdPool

/-!
# The fourteen even-grade populations at square sum 115

The first fibre has odd population in the unknown grade,
so the top possible value of its power sum is excluded.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The two rows have multiplicities two and three in grade one. -/
@[expose]
def mixed : Shape := ((0,1,1),(1,1,1))

/-- The two even-grade triples in their row order. -/
@[expose]
def profiles : List (Nine.Triple × Nine.Triple) :=
  [((0,4,9),(0,3,3)),
   ((0,4,9),(1,1,4)),
   ((0,4,9),(1,4,1)),
   ((0,9,4),(0,3,3)),
   ((0,9,4),(1,1,4)),
   ((0,9,4),(1,4,1)),
   ((0,5,8),(0,1,5)),
   ((0,5,8),(0,5,1)),
   ((0,8,5),(0,1,5)),
   ((0,8,5),(0,5,1)),
   ((2,2,9),(0,1,5)),
   ((2,2,9),(0,5,1)),
   ((2,9,2),(0,1,5)),
   ((2,9,2),(0,5,1))]

theorem listed {D E : Strip} {x y : Third.Row}
    (l : x = Third.read D mixed.1) (r : y = Third.read E mixed.2)
    (mem : (x,y) ∈ Third.pool mixed) (size : Third.square x.1 + Third.square y.1 = 115) :
    (triple D 0 1,triple E 0 1) ∈ profiles ∧ ¬ 2 ∣ D 1 1 := by
  have all : ((Third.pool mixed).all fun z =>
      decide (Third.square z.1.1 + Third.square z.2.1 = 115 →
        (z.1.1,z.2.1) ∈ profiles ∧ ¬ 2 ∣ z.1.2.2.2.1)) = true := by decide +kernel
  have q : (x.1,y.1) ∈ profiles ∧ ¬ 2 ∣ x.2.2.2.1 :=
    (of_decide_eq_true (List.all_eq_true.mp all _ mem)) size
  subst x y
  exact q

end ConductorDescent.Interval.Prism
