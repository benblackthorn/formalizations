module

public import ConductorDescent.Interval.ForceCheck

/-!
# Linear separation for grades 0125 and 0126
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

theorem exclude_125126 {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Occurs G ((1,2,5), (1,2,6)) := by
  apply reject n (by decide) (by decide)
  decide +kernel

end ConductorDescent.Interval.Force
