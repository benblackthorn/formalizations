module

public import Cyc22SquareKeelInner65

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem negative65 (p : Rig) (h : p.ok) : Safe p := by
  rcases high65_cover h with ⟨i,rfl⟩|⟨s,i,rfl⟩|⟨s,i,rfl⟩
  · exact plain_guard65 i
  · exact lake_guard65 s i
  · exact hill_guard65 s i

/-- Equality of the original ordered finsets, prior to cardinality. -/
theorem all_original65 {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    tier q 6 5=lists65 :=
  Finset.Subset.antisymm (tier65_in hq negative65) (lists65_in hq)

theorem tier65_card {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (tier q 6 5).card=2057000 := by
  rw [all_original65 hq,lists65_size]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
