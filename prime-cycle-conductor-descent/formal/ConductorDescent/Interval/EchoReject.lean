module

public import ConductorDescent.Interval.EchoSpec
public import ConductorDescent.Interval.ThirdTables
import ConductorDescent.Interval.EchoRead
import ConductorDescent.Interval.EchoProfiles
import ConductorDescent.Interval.EchoOne
import ConductorDescent.Interval.EchoTwo
import ConductorDescent.Interval.EchoThree
import ConductorDescent.Interval.EchoFour
import ConductorDescent.Interval.EchoFive
import ConductorDescent.Interval.EchoSix
import ConductorDescent.Interval.EchoSeven
import ConductorDescent.Interval.EchoEight
import ConductorDescent.Interval.EchoNine
import ConductorDescent.Interval.MomentSwap

/-!
# No pair of grade rows 0125 and 0125

Row exchange reduces the projected populations to the nine
pairs whose moment and exact count tests have been checked.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

private theorem checked (p : Third.Row × Third.Row) (h : p ∈ profiles) : test p = true := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact caseOne
  · exact caseTwo
  · exact caseThree
  · exact caseFour
  · exact caseFive
  · exact caseSix
  · exact caseSeven
  · exact caseEight
  exact caseNine

theorem exclude {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Third.Occurs G shape := by
  intro h
  obtain ⟨A,B,D,E,d,m⟩ := h.fibres n (by decide +kernel) (by decide)
  rcases listed m with l | r
  · exact reject d (checked _ l)
  exact reject (Moment.swap d) (checked _ r)

end ConductorDescent.Interval.Echo
