module

public import Cyc22SquareTideSingletonTickets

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

/-- Only the opposite multiplier branch. The tests enumerate single
packets of keys, not ordered pairs of physical shores. -/
theorem reflected_two : ((nonzeroPacket 2).filter symmetricKeys).card=5 := by decide +kernel
theorem reflected_three : ((nonzeroPacket 3).filter symmetricKeys).card=0 := by decide +kernel
theorem reflected_four : ((nonzeroPacket 4).filter symmetricKeys).card=10 := by decide +kernel
theorem reflected_five : ((nonzeroPacket 5).filter symmetricKeys).card=0 := by decide +kernel

theorem opposite_count :
    (oppositeDeck 2).card=25 ∧ (oppositeDeck 3).card=0 ∧
    (oppositeDeck 4).card=50 ∧ (oppositeDeck 5).card=0 := by
  simp only [oppositeDeck,Finset.card_product,reflected_two,reflected_three,
    reflected_four,reflected_five]
  decide +kernel

end Tide
end Regular
end Grading
end Cyc22.Rect
