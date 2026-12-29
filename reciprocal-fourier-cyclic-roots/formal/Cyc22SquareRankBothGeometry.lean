module

public import Cyc22SquareUnionSix

public section

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

/-- A lower rank bound on the actual admitted ordering transfers to every
original fitted cell with a rank loss, by the native same-root transpose. -/
theorem on_both_rank {q : ℂ} (hq : IsPrimitiveRoot q 22) {m n : ℕ}
    (lower : ∀ p ∈ admitted m m, n ≤ (block q p.1 p.2).rank)
    (p : Cell) (h : p ∈ losses q m) : n ≤ (subFourier q p.1 p.2).rank := by
  have size := (loss_iff q m p).mp h
  have eq : p.1.card=p.2.card := size.1.trans size.2.1.symm
  rcases (loss_directions hq m p).mp h with a|b
  · have r := lower p (Finset.mem_filter.mp a).1
    rwa [Orbit.block_subFourier] at r
  · have r := lower p.swap (Finset.mem_filter.mp b).1
    rwa [rank_turn q p eq,Orbit.block_subFourier] at r

end Singleton

end Regular

end Grading

end Cyc22.Rect
