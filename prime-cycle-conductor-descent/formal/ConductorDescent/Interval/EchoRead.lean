module

public import ConductorDescent.Interval.EchoSound
import ConductorDescent.Interval.EchoLaws
import ConductorDescent.Interval.MomentSingleton

/-!
# Reading the seven checked lists from the two rows

The test uses the two marked colours separately.
The common grade-one data use a single entry containing
the paired second moment.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

theorem reject {A B : Grid} {D E : Strip} (h : Diagram A B D E shape)
    (pass : test (Third.read D shape.1,Third.read E shape.2) = true) : False := by
  have x := Moment.singleton (i := 1) h.left (by decide)
  have y := Moment.singleton (i := 1) h.right (by decide)
  have pair : (first A 1, second A 1 + second B 1) ∈
      Wheel.coupled (triple D 1 1) (triple E 1 1) :=
    List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨y,decide_eq_true (common h)⟩,rfl⟩⟩
  obtain ⟨valid,all⟩ := Bool.and_eq_true_iff.mp pass
  exact inconsistent (l := lists (Third.read D shape.1) (Third.read E shape.2))
    (e := (first A 0,second A 0)) (f := (first B 0,second B 0)) (derive h)
    (Moment.singleton (i := 0) h.left (by decide))
    (Moment.singleton (i := 0) h.right (by decide)) pair
    (Moment.singleton (i := 2) h.left (by decide))
    (Moment.singleton (i := 2) h.right (by decide))
    (Moment.singleton (i := 5) h.left (by decide))
    (Moment.singleton (i := 5) h.right (by decide)) valid all

end ConductorDescent.Interval.Echo
