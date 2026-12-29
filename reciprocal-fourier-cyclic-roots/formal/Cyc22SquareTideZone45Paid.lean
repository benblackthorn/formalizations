module

public import Cyc22TideTotal45
public import Cyc22SquareTideZone45Y46N47D0
public import Cyc22SquareTideZone45Y46N220D0
public import Cyc22SquareTideZone45Y46N234D0
public import Cyc22SquareTideZone45Y46N241D0
public import Cyc22SquareTideZone45Y46N361D0
public import Cyc22SquareTideZone45Y46N570D0
public import Cyc22SquareTideZone45Y53N47D0
public import Cyc22SquareTideZone45Y53N220D0
public import Cyc22SquareTideZone45Y53N234D0
public import Cyc22SquareTideZone45Y53N241D0
public import Cyc22SquareTideZone45Y53N361D0
public import Cyc22SquareTideZone45Y53N570D0
public import Cyc22SquareTideZone45Y240N47D0
public import Cyc22SquareTideZone45Y240N220D0
public import Cyc22SquareTideZone45Y240N234D0
public import Cyc22SquareTideZone45Y240N241D0
public import Cyc22SquareTideZone45Y240N361D0
public import Cyc22SquareTideZone45Y240N570D0
public import Cyc22SquareTideZone45Y360N47D0
public import Cyc22SquareTideZone45Y360N220D0
public import Cyc22SquareTideZone45Y360N234D0
public import Cyc22SquareTideZone45Y360N241D0
public import Cyc22SquareTideZone45Y360N361D0
public import Cyc22SquareTideZone45Y360N570D0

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

namespace Zone45

theorem exhaustive : ∀ Y∈letters 4,∀ N∈letters 5,covers 4 5 Y N slate := by
  intro Y y N n
  change Y∈({decode 46,decode 53,decode 240,decode 360} : Finset (Finset Key)) at y
  change N∈({decode 47,decode 220,decode 234,
    decode 241,decode 361,decode 570} : Finset (Finset Key)) at n
  simp only [Finset.mem_insert,Finset.mem_singleton] at y n
  rcases y with rfl|rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl|rfl|rfl|rfl
  · exact verify46n47
  · exact verify46n220
  · exact verify46n234
  · exact verify46n241
  · exact verify46n361
  · exact verify46n570
  · exact verify53n47
  · exact verify53n220
  · exact verify53n234
  · exact verify53n241
  · exact verify53n361
  · exact verify53n570
  · exact verify240n47
  · exact verify240n220
  · exact verify240n234
  · exact verify240n241
  · exact verify240n361
  · exact verify240n570
  · exact verify360n47
  · exact verify360n220
  · exact verify360n234
  · exact verify360n241
  · exact verify360n361
  · exact verify360n570

theorem original_cost {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (slab q 4 5).card=5945940 := by
  exact (book_receipt hq (by decide) (by decide) (by decide) permitted exhaustive).trans
    total_price

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
