module

import Cyc22EraseLiveLabels
public import Cyc22EraseLiveThreeOneRow

public import Cyc22EraseLiveThreeTwoRows

public section

/- Actual original labels. The second unit change acts on the first
   transformed root. Neither sign nor column order is silently reset. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
variable {q : ℂ} {A V : Finset G}

theorem complete {R C : Finset G} (hq : IsPrimitiveRoot q 22)
    (seat : Ready R C) (live : Live q R C) : Radial q R C := by
  have nz : (doubled R).card ≠ 0 := Mix.no_empty hq seat live
  have no : (doubled R).card ≠ 1 := Mix.no_one hq seat live
  have f := seat.1.branch
  unfold Branch at f
  rcases f with ⟨z,_⟩|⟨o,_⟩|⟨t,_⟩
  · exact (nz z).elim
  · exact (no o).elim
  exact ready_two hq seat live t

theorem width_three (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q A V)
    (small : Split.width V = 3) : Radial q A V := by
  obtain ⟨a,b,u,_,_,h₁,l₁,t₁⟩ := counted hq n small
  obtain ⟨c,d,v,_,_,h₂,l₂,t₂⟩ := counted_again h₁ u l₁
  exact t₁.mp (t₂.mp (complete h₂ v l₂))

theorem test_three (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q A V)
    (small : Split.width V = 3) : LiveBridge.Test q A V :=
  (LiveBridge.tested hq (LiveTwo.live n)).mpr (width_three hq n small)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
