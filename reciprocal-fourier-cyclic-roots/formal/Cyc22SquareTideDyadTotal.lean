module

public import Cyc22SquareTideZone23Paid
public import Cyc22SquareTideZone24Paid
public import Cyc22SquareTideZone25Paid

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

theorem dyad_total {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (lane q 2 3).card=2165900 := by
  rw [lane_step q 2 3,lane_step q 2 4,lane_step q 2 5,lane_end q 2,
    Zone23.original_cost hq,Zone24.original_cost hq,Zone25.original_cost hq]

theorem after_dyad {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (losses q 10).card=2*(2211880+(lane q 3 4).card+(lane q 4 5).card) := by
  rw [after_singleton hq,dyad_total hq]

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
