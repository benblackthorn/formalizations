module

public import Cyc22TideTotal34
public import Cyc22SquareTideZone34Y52N46D0
public import Cyc22SquareTideZone34Y52N53D0
public import Cyc22SquareTideZone34Y52N240D0
public import Cyc22SquareTideZone34Y52N360D0
public import Cyc22SquareTideZone34Y97N46D0
public import Cyc22SquareTideZone34Y97N53D0
public import Cyc22SquareTideZone34Y97N240D0
public import Cyc22SquareTideZone34Y97N360D0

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

namespace Zone34

theorem exhaustive : ∀ Y∈letters 3,∀ N∈letters 4,covers 3 4 Y N slate := by
  intro Y y N n
  change Y∈({decode 52,decode 97} : Finset (Finset Key)) at y
  change N∈({decode 46,decode 53,decode 240,decode 360} : Finset (Finset Key)) at n
  simp only [Finset.mem_insert,Finset.mem_singleton] at y n
  rcases y with rfl|rfl <;> rcases n with rfl|rfl|rfl|rfl
  · exact verify52n46
  · exact verify52n53
  · exact verify52n240
  · exact verify52n360
  · exact verify97n46
  · exact verify97n53
  · exact verify97n240
  · exact verify97n360

theorem original_cost {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (slab q 3 4).card=3968800 := by
  exact (book_receipt hq (by decide) (by decide) (by decide) permitted exhaustive).trans
    total_price

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
