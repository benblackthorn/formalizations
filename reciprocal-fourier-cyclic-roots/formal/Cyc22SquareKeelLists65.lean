module

public import Cyc22SquareKeelPanels65

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- The union of the four sets of cells indexed by the two modes. -/
@[expose] def lists65 := (panel65 false false ∪ panel65 true false) ∪
    (panel65 false true ∪ panel65 true true)

set_option maxRecDepth 4096 in
theorem different_modes :
    Disjoint (panel65 false false ∪ panel65 true false)
      (panel65 false true ∪ panel65 true true) := by
  refine Finset.disjoint_left.mpr ?_
  intro c h k
  rcases Finset.mem_union.mp h with x|x <;> rcases Finset.mem_union.mp k with y|y
  · exact (Finset.disjoint_left.mp (different65 (b:=false) (d:=false)
      (b':=false) (d':=true) (by decide))) x y
  · exact (Finset.disjoint_left.mp (different65 (b:=false) (d:=false)
      (b':=true) (d':=true) (by decide))) x y
  · exact (Finset.disjoint_left.mp (different65 (b:=true) (d:=false)
      (b':=false) (d':=true) (by decide))) x y
  · exact (Finset.disjoint_left.mp (different65 (b:=true) (d:=false)
      (b':=true) (d':=true) (by decide))) x y

theorem lists65_size : lists65.card=2057000 := by
  have h (d : Bool) : Disjoint (panel65 false d) (panel65 true d) :=
    different65 (by simp)
  rw [lists65,Finset.card_union_of_disjoint different_modes,
    Finset.card_union_of_disjoint (h false),Finset.card_union_of_disjoint (h true)]
  simp only [panel65_card]; decide

set_option maxRecDepth 4096 in
theorem lists65_in {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    lists65 ⊆ tier q 6 5 := by
  intro c h
  rcases Finset.mem_union.mp h with e|e <;> rcases Finset.mem_union.mp e with t|t
  · exact panel65_in hq false false t
  · exact panel65_in hq true false t
  · exact panel65_in hq false true t
  · exact panel65_in hq true true t

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
