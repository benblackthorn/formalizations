module

public import Cyc22SquareTideOpposites

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The order-five branch has a whole character packet on the high side.
The low two-set may use either character, independently. -/
theorem tinted_two : ((nonzeroPacket 2).filter oneColor).card=20 := by decide +kernel

theorem full_small {s : ℕ} (d : s≠5) :
    ((nonzeroPacket s).filter fullColor).card=0 := by
  apply Finset.card_eq_zero.mpr
  ext A
  simp only [Finset.notMem_empty,iff_false]
  intro e
  obtain ⟨k,t⟩ := Finset.mem_filter.mp e
  have a := (nonzero_read.mp k).1
  apply d
  rw [←a]
  rcases t with rfl|rfl <;> decide +kernel

theorem full_five : ((nonzeroPacket 5).filter fullColor).card=2 := by decide +kernel

theorem color_count :
    (colorDeck 2).card=0 ∧ (colorDeck 3).card=0 ∧
    (colorDeck 4).card=0 ∧ (colorDeck 5).card=40 := by
  simp only [colorDeck,Finset.card_product,tinted_two,
    full_small (s:=2) (by decide),full_small (s:=3) (by decide),
    full_small (s:=4) (by decide),full_five]
  decide +kernel

end Tide
end Regular
end Grading
end Cyc22.Rect
