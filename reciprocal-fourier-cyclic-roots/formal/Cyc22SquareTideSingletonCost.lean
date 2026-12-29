module

public import Cyc22SquareTideFifths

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

theorem singleton_cost {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {s : ℕ} (t : 1<s) (w : s≤5) :
    (slab q 1 s).card=2*(11*((highBits s).card*(11*
      ((oppositeDeck s).card+(colorDeck s).card)))) := by
  rw [ticketsOne_exact hq t w,Finset.card_image_iff.mpr (ticketsOne_inj w)]
  simp only [ticketsOne,Finset.card_product,Finset.card_union_of_disjoint (distinct_decks s),
    show (Finset.univ : Finset Key).card=11 by decide,
    show (Finset.univ : Finset Bool).card=2 by decide]

theorem first_lane {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (lane q 1 2).card=45980 := by
  obtain ⟨o2,o3,o4,o5⟩ := opposite_count
  obtain ⟨c2,c3,c4,c5⟩ := color_count
  rw [lane_step q 1 2,lane_step q 1 3,lane_step q 1 4,lane_step q 1 5,lane_end q 1,
    singleton_cost hq (s:=2) (by decide) (by decide),
    singleton_cost hq (s:=3) (by decide) (by decide),
    singleton_cost hq (s:=4) (by decide) (by decide),
    singleton_cost hq (s:=5) (by decide) (by decide),
    o2,o3,o4,o5,c2,c3,c4,c5]
  decide

theorem after_singleton {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (losses q 10).card=2*(45980+(lane q 2 3).card+(lane q 3 4).card+
      (lane q 4 5).card) := by
  rw [Singleton.two_cards hq 10,original_lanes,first_lane hq]

end Tide
end Regular
end Grading
end Cyc22.Rect
