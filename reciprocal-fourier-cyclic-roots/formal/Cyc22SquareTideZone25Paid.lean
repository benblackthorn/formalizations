module

public import Cyc22TideTotal25
public import Cyc22SquareTideZone25Y96N47D0
public import Cyc22SquareTideZone25Y96N220D0
public import Cyc22SquareTideZone25Y96N234D0
public import Cyc22SquareTideZone25Y96N241D0
public import Cyc22SquareTideZone25Y96N361D0
public import Cyc22SquareTideZone25Y96N570D0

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

namespace Zone25

theorem exhaustive : ∀ Y∈letters 2,∀ N∈letters 5,covers 2 5 Y N slate := by
  intro Y y N n
  change Y∈({decode 96} : Finset (Finset Key)) at y
  change N∈({decode 47,decode 220,decode 234,
    decode 241,decode 361,decode 570} : Finset (Finset Key)) at n
  simp only [Finset.mem_insert,Finset.mem_singleton] at y n
  rcases y with rfl
  rcases n with rfl|rfl|rfl|rfl|rfl|rfl
  · exact verify96n47
  · exact verify96n220
  · exact verify96n234
  · exact verify96n241
  · exact verify96n361
  · exact verify96n570

theorem original_cost {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (slab q 2 5).card=1028500 := by
  exact (book_receipt hq (by decide) (by decide) (by decide) permitted exhaustive).trans
    total_price

end Zone25

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
