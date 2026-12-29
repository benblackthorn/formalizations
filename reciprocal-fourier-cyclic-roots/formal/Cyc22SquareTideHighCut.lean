module

public import Cyc22SquareTideLowerProbe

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

/-- Test the overlap bound and the reduced matrix for the second tile. -/
@[expose] def acceptedHigh (r s : ℕ) (Q : Tile) : Bool :=
  decide ((Q.2ᶜ ∩ Q.1).card<r) && blank s (probe r s Q.2ᶜ Q.1)

theorem high_required {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (ord : r<s) (hi : s≤5) {T : Duel} (h : T∈centered r s) :
    acceptedHigh r s T.2=true := by
  obtain ⟨x,y,a,b⟩ := centered_read.mp h
  have k := (original_test hq (bare_size x) (bare_size y)).mp b
  have m := size_ready y
  have n := size_ready x
  have e := x.1
  have t : (block q (bare T.1) (bare T.2)).rank < (bare T.2).card := by
    rw [bare_size y]
    exact k
  have v : ¬permits T.2.2ᶜ T.2.1 (10-r) r := by
    rw [show 10-r=(T.1.2ᶜ).card by omega,←e]
    exact Keel.necessary hq (bed_read false T.1.2ᶜ T.1.1) (bed_read false T.2.2ᶜ T.2.1)
      (by omega) (by omega) (by omega) t
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,probe_required m y.1 ord v⟩

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
