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
namespace Tally

/-- The short list contains exactly the entries that still need a ledger check. -/
@[expose] def row (L : List (ℕ × ℕ)) (y n : ℕ) (zs : List ℕ) (d : ℕ) : Bool :=
  zs.all (fun z => !Fast.possible y z n d || decide ((z,d) ∈ L) ||
    !catchTen ((decode y,decode z),(decode n,decode d)))

/-- The ledger proves the bit mask encodings are canonical for the survivors. -/
theorem checked {r s y n : ℕ} {A : Book} {zs ds : List ℕ} (L : List (ℕ × ℕ))
    (good : faithful r s A)
    (record : ∀ q ∈ L, (y,q.1,n,q.2) ∈ A)
    (low : ∀ {Z : Finset Key}, Z ∈ bunch (r+1) → Lead (decode y,Z) → digitCode Z ∈ zs)
    (high : ∀ {D : Finset Key}, D ∈ bunch (s+1) → acceptedHigh r s (decode n,D) = true →
      Lead (decode n,D) → digitCode D ∈ ds)
    (check : ds.all (row L y n zs) = true) :
    covers r s (decode y) (decode n) A := by
  intro _ _ D hd _ ha hl Z hz _ h hzLead
  have ok := List.all_eq_true.mp check (digitCode D) (high hd ha hl)
  have yes := List.all_eq_true.mp ok (digitCode Z) (low hz hzLead)
  have hit : catchTen ((decode y,decode (digitCode Z)),(decode n,decode (digitCode D))) = true := by
    simpa only [unpackAll] using h
  have rank := Fast.of_catchTen hit
  have mem : (digitCode Z,digitCode D) ∈ L := by
    rw [rank,hit] at yes
    simpa using yes
  have listed := record _ mem
  have code := (good _ listed).1
  change encodeWord ((decode y,decode (digitCode Z)),(decode n,decode (digitCode D))) =
    (y,digitCode Z,n,digitCode D) at code
  rw [unpackAll,unpackAll] at code
  rw [code]
  exact listed

end Tally
end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
