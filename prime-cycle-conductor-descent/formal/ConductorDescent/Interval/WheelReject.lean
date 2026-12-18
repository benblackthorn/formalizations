module

public import ConductorDescent.Interval.WheelCheck
import ConductorDescent.Interval.WheelLaws
import ConductorDescent.Interval.WheelLeft
import ConductorDescent.Interval.WheelRight
import ConductorDescent.Interval.MomentSwap

/-!
# At order twenty-seven the two grade rows cannot both be 0124

The projected populations select one of the four cases
after a possible row exchange. The three cyclic equations
are incompatible with each case.
-/

public section

namespace ConductorDescent.Interval.Wheel

universe u v

open Finset Digits Triad Moment

variable {A B : Grid} {D E : Strip}

private theorem paired (h : Diagram A B D E shape) (i : Fin 7)
    (ne : i ≠ 0) (m : counts shape.1 1 i = 1) (z : counts shape.1 1 (-i) = 0) :
    (first A i, second A i + second B i) ∈
      coupled (triple D i 1) (triple E i 1) := by
  have l := Moment.singleton h.left m
  have r := Moment.singleton h.right m
  rw [decide_eq_false ne] at l r
  refine List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨r,decide_eq_true ?_⟩,rfl⟩⟩
  change first A i + first B i = 0
  rw [opposite h i z, add_neg_cancel]

private theorem reject (h : Diagram A B D E shape)
    (m : Listed (Third.read D shape.1) (Third.read E shape.2)) : False := by
  obtain ⟨i,j,l,r⟩ := m
  have t : test (Third.read D shape.1) (Third.read E shape.2) = true := by
    rw [l,r]
    cases i
    · exact testRight j
    exact testLeft j
  exact inconsistent t (paired h 1 (by decide) (by decide) (by decide))
    (paired h 2 (by decide) (by decide) (by decide))
    (paired h 4 (by decide) (by decide) (by decide)) (cyclic h)

theorem exclude {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Third.Occurs G shape := by
  intro h
  obtain ⟨A,B,D,E,d,m⟩ := h.fibres n (by decide +kernel) (by decide)
  rcases listed m with l | r
  · exact reject d l
  exact reject (Moment.swap d) r

end ConductorDescent.Interval.Wheel
