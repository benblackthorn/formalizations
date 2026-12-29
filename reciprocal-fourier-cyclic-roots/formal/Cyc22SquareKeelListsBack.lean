module

public import Cyc22SquareKeelLists65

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

set_option maxRecDepth 4096 in
theorem slot_in_lists (b d : Bool) (x : Crew) (y : Reel)
    (a : rowMode x=b) (c : highMode y=d) (i : Fin (batch b d)) :
    print65 x y (ticket b d i).1 (ticket b d i).2 ∈ lists65 := by
  have f : print65 x y (ticket b d i).1 (ticket b d i).2 ∈ panel65 b d :=
    Finset.mem_image.mpr ⟨(⟨x,a⟩,⟨y,c⟩,i),Finset.mem_univ _,rfl⟩
  cases b <;> cases d
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl f)))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl f)))
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr f)))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr f)))

set_option maxRecDepth 4096 in
theorem inverse65 {x : Crew} {y : Reel} {p : Rig} {Z : FiveSlots}
    (h : highMode y=p.full) (v : occurs p Z (rowMode x)) :
    print65 x y p Z ∈ lists65 := by
  obtain ⟨i,e⟩ := v
  have a := slot_in_lists _ _ x y rfl h i
  rw [e] at a
  exact a

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
