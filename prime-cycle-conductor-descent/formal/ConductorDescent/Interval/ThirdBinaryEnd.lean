module

public import ConductorDescent.Interval.ForceCriterion
import ConductorDescent.Interval.DoubleReject
import ConductorDescent.Interval.CrossReject
import ConductorDescent.Interval.WheelReject
import ConductorDescent.Interval.EchoReject

/-!
# Descent at forty-nine reduces to the two binary shapes

Every shape surviving the linear tests with more than
two grades violates at least one projected moment or count.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

theorem binary_criterion {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    normalizedPairs 49 G = normalizedPairs 7 G ↔
      ¬ Occurs G ((0,1,1),(0,1,1)) ∧ ¬ Occurs G ((0,1,1),(1,1,1)) := by
  rw [Force.criterion n]
  constructor
  · exact fun all => ⟨all _ (by decide),all _ (by decide)⟩
  rintro ⟨l,r⟩ p hp
  simp only [Force.cases,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact l
  · exact r
  · exact Double.exclude n
  · exact Wheel.exclude n
  · exact Echo.exclude n
  exact Cross.exclude n

end ConductorDescent.Interval.Third
