module

public import Cyc22SquareTideWindows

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

/-- Sum the orbit sizes of the decoded words and include the translation and layer choices. -/
@[expose] def actualPrice (s : ℕ) (A : Book) : ℕ :=
  (242*(highBits s).card)*(∑ w∈A,price (printWord w))

theorem book_receipt {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (lo : 2≤r) (ord : r<s) (hi : s≤5) {A : Book}
    (a : faithful r s A)
    (u : ∀ Y∈letters r,∀ N∈letters s,covers r s Y N A) :
    (slab q r s).card=actualPrice s A := by
  rewrite [slab_total hq (lt_of_lt_of_le (by decide : 0 < 2) lo) ord hi,
    all_windows hq lo ord hi a u, Finset.sum_image (book_inj a)]
  rfl

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
