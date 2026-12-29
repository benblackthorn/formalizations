module

public import Cyc22SquareTideZone23Y96N52D0
public import Cyc22SquareTideZone23Y96N97D0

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

namespace Zone23

theorem exhaustive : ∀ Y∈letters 2,∀ N∈letters 3,covers 2 3 Y N slate := by
  intro Y y N n
  change Y∈({decode 96} : Finset (Finset Key)) at y
  change N∈({decode 52,decode 97} : Finset (Finset Key)) at n
  simp only [Finset.mem_insert,Finset.mem_singleton] at y n
  rcases y with rfl
  rcases n with rfl|rfl
  · exact verify96n52
  · exact verify96n97

theorem original_cost {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (slab q 2 3).card=411400 := by
  rw [book_receipt hq (by decide) (by decide) (by decide) permitted exhaustive]; decide

end Zone23

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
