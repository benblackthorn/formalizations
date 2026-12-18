module

public import ConductorDescent.Interval.ForceCheck

/-!
# Linear separation for grades 0013 and 0136
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

theorem exclude_013136 {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Occurs G ((0,1,3), (1,3,6)) := by
  apply reject n (by decide) (by decide)
  decide +kernel

end ConductorDescent.Interval.Force
