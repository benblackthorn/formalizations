module

public import ConductorDescent.Interval.DoubleCheck
public import ConductorDescent.Interval.DoubleProfiles

/-!
# Checking the six first-row possibilities

Each check includes all the corresponding partners on
the second row.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

private noncomputable def passes (p : Third.Row × List Third.Row) : Bool :=
  p.2.all (test p.1)

private theorem row0 : passes profiles[0] = true := by decide +kernel

private theorem row1 : passes profiles[1] = true := by decide +kernel

private theorem row2 : passes profiles[2] = true := by decide +kernel

private theorem row3 : passes profiles[3] = true := by decide +kernel

private theorem row4 : passes profiles[4] = true := by decide +kernel

private theorem row5 : passes profiles[5] = true := by decide +kernel

theorem checked {x y : Third.Row} (h : (x,y) ∈ Third.pool shape) : test x y = true := by
  obtain ⟨ys,hx,hy⟩ := listed h
  have all : passes (x,ys) = true := by
    have a : ∀ p ∈ profiles, passes p = true := by
      intro p h
      simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact row0
      · exact row1
      · exact row2
      · exact row3
      · exact row4
      exact row5
    exact a _ hx
  exact List.all_eq_true.mp all _ hy

end ConductorDescent.Interval.Double
