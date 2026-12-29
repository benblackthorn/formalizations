module

public import BHP12KeyRanks
public import BHP12KeyCanonical

import BHP12MaximumSolution

public section

/- Transfer is directional: every supplied competitor must pass the
   entry test, and the marked operand must be the specified instance. -/
noncomputable section

namespace BHP12Maximum.KeyFirst
open Butson.ShiftChart.BaseComparison (exceptional)
open Filter Topology

/-- Every indexed seed has a limiting gap density bounded by the distinguished seed's limit. -/
@[expose] def Comparison (M : Tuple → Board) (J : Board) : Prop :=
  ∃ m : ℝ, Tendsto (value J) atTop (𝓝 m) ∧
    ∀ π : Tuple, ∃ x : ℝ, Tendsto (value (M π)) atTop (𝓝 x) ∧ x ≤ m

theorem transfer {M : Tuple → Board} {J : Board}
    (law : ∀ π, Agrees (M π) (column π)) (marked : J = M exceptional) :
    Comparison M J := by
  obtain ⟨m,hm,comp⟩ := Readback.maximum
  refine ⟨m,?_,?_⟩
  · rw [marked,read (law exceptional),← Readback.marked]
    exact hm
  · intro π
    obtain ⟨x,hx,b⟩ := comp π
    refine ⟨x,?_,b⟩
    rw [read (law π)]
    exact hx

theorem indexed_maximum : Comparison indexed (indexed exceptional) :=
  transfer indexed_agrees rfl

end BHP12Maximum.KeyFirst
