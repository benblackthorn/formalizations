module

public import Cyc22TideTotal35
public import Cyc22SquareTideZone35Y52N47D0
public import Cyc22SquareTideZone35Y52N220D0
public import Cyc22SquareTideZone35Y52N234D0
public import Cyc22SquareTideZone35Y52N241D0
public import Cyc22SquareTideZone35Y52N361D0
public import Cyc22SquareTideZone35Y52N570D0
public import Cyc22SquareTideZone35Y97N47D0
public import Cyc22SquareTideZone35Y97N220D0
public import Cyc22SquareTideZone35Y97N234D0
public import Cyc22SquareTideZone35Y97N241D0
public import Cyc22SquareTideZone35Y97N361D0
public import Cyc22SquareTideZone35Y97N570D0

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

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Zone35

theorem exhaustive : ∀ Y∈letters 3,∀ N∈letters 5,covers 3 5 Y N slate := by
  intro Y y N n
  change Y∈({decode 52,decode 97} : Finset (Finset Key)) at y
  change N∈({decode 47,decode 220,decode 234,
    decode 241,decode 361,decode 570} : Finset (Finset Key)) at n
  simp only [Finset.mem_insert,Finset.mem_singleton] at y n
  rcases y with rfl|rfl <;> rcases n with rfl|rfl|rfl|rfl|rfl|rfl
  · exact verify52n47
  · exact verify52n220
  · exact verify52n234
  · exact verify52n241
  · exact verify52n361
  · exact verify52n570
  · exact verify97n47
  · exact verify97n220
  · exact verify97n234
  · exact verify97n241
  · exact verify97n361
  · exact verify97n570

theorem original_cost {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (slab q 3 5).card=2386120 := by
  exact (book_receipt hq (by decide) (by decide) (by decide) permitted exhaustive).trans
    total_price

end Zone35

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
