module

public import ConductorDescent.Interval.CrossSpec
public import ConductorDescent.Interval.ThirdTables
import ConductorDescent.Interval.CrossLaws
import ConductorDescent.Interval.CrossProfiles
import ConductorDescent.Interval.CrossSound
import ConductorDescent.Interval.CrossForward
import ConductorDescent.Interval.CrossBackward
import ConductorDescent.Interval.MomentSingleton

/-!
# No pair of grade rows 0125 and 0134

The first marked trace is sufficient to recover both
opposed pairs once the entries at grades one and two
on the first row are given.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

private theorem checked {x y : Third.Row} (h : (x,y) ∈ Third.pool shape) :
    test x y = true := by
  rcases listed h with ⟨i,j,rfl,rfl⟩ | ⟨i,j,rfl,rfl⟩
  · exact forward i j
  exact backward j i

theorem exclude {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Third.Occurs G shape := by
  intro h
  obtain ⟨A,B,D,E,d,m⟩ := h.fibres n (by decide +kernel) (by decide)
  have x := Moment.singleton (i := 1) d.left (by decide)
  have y := Moment.singleton (i := 1) d.right (by decide)
  have pair : (first A 1, second A 1 + second B 1) ∈
      Wheel.coupled (triple D 1 1) (triple E 1 1) :=
    List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨y,decide_eq_true (common d)⟩,rfl⟩⟩
  exact inconsistent (e := (first A 0,second A 0)) (f := (first B 0,second B 0))
    (derive d) (Moment.singleton (i := 0) d.left (by decide))
    (Moment.singleton (i := 0) d.right (by decide)) pair
    (Moment.singleton (i := 2) d.left (by decide))
    (Moment.singleton (i := 5) d.left (by decide))
    (Moment.singleton (i := 3) d.right (by decide))
    (Moment.singleton (i := 4) d.right (by decide)) (checked m)

end ConductorDescent.Interval.Cross
