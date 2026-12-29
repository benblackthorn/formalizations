module

public import Cyc22TideFastGuard
public import Cyc22TideMasks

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
namespace Cover

/-- Discard a pair only when a necessary rank test or the exact detector fails. -/
@[expose] def test (A : Book) (y n d z : ℕ) : Bool :=
  !Fast.possible y z n d ||
    decide (encodeWord ((decode y,decode z),(decode n,decode d)) ∈ A) ||
    !catchTen ((decode y,decode z),(decode n,decode d))

/-- All partners in the list are covered for the specified high mask. -/
@[expose] def row (A : Book) (y n : ℕ) (zs : List ℕ) (d : ℕ) : Bool :=
  zs.all (test A y n d)

/-- Factor out the single-mask tests before the paired rank checks. -/
theorem from_lists {r s y n : ℕ} {A : Book} {zs ds : List ℕ}
    (low : ∀ {Z : Finset Key}, Z ∈ bunch (r+1) → Lead (decode y,Z) → digitCode Z ∈ zs)
    (high : ∀ {D : Finset Key}, D ∈ bunch (s+1) → acceptedHigh r s (decode n,D) = true →
      Lead (decode n,D) → digitCode D ∈ ds)
    (check : ds.all (row A y n zs) = true) :
    covers r s (decode y) (decode n) A := by
  intro _ _ D hd _ ha hl Z hz _ h hzLead
  have ok := List.all_eq_true.mp check (digitCode D) (high hd ha hl)
  have yes := List.all_eq_true.mp ok (digitCode Z) (low hz hzLead)
  have hit : catchTen ((decode y,decode (digitCode Z)),(decode n,decode (digitCode D))) = true := by
    simpa only [unpackAll] using h
  have rank := Fast.of_catchTen hit
  unfold test at yes
  rw [rank,hit,unpackAll,unpackAll] at yes
  simpa using yes

end Cover
end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
