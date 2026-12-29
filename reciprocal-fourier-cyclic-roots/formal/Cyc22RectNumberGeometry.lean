module

public import Cyc22RectOriginal
public import Cyc22GapTwoLocalGeometry
import Mathlib.Data.Finset.Card

public section

open scoped BigOperators Classical

namespace Cyc22.Rect

open Cyc22.Shared93 Cyc22.Shared93.Dual Cyc22.Shared93.Orbit Cyc22.GapThree
open Cyc22.GapTwo.LocalRoute

/-- Physical capacities with the smaller shore first. -/
@[expose] def capacity (p : Cell) : Prop :=
  high p.1 + shared p.2 ≤ p.2.card ∧ high p.2 + shared p.1 ≤ p.2.card

theorem figures (L : Shore) :
    high L+low L=L.card ∧ low L≤high L ∧ L.card≤11+shared L := by
  obtain ⟨l,X,Y,h,ord,_,x,y,u⟩ := original_bits L
  have labels := (h.split (fun _ => 0)).1
  have cap : (X ∪ Y).card ≤ 11 := by
    calc
      _ ≤ (Finset.univ : Finset Key).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 11 := by rw [Finset.card_univ]; exact ZMod.card 11
  have sum := Finset.card_union_add_card_inter X Y
  exact ⟨by omega,by omega,by omega⟩

end Cyc22.Rect
