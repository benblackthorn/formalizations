module

public import Cyc22SquareKeelShadows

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

theorem dry_side : ∀ i,(dry i).1.side=none := by decide +kernel
theorem wet_side : ∀ i,(wet i).1.side=some (dye i) := by decide +kernel

theorem dry_ok : ∀ i,usable (dry i).1 (dry i).2 := by decide +kernel
theorem wet_ok : ∀ i,usable (wet i).1 (wet i).2 := by decide +kernel

/-- Separation of unmarked voucher indices by the three observed sets. -/
abbrev clearSep (i : Fin 84) := ∀ j,observe (dry i)=observe (dry j) → i=j
/-- Separation of marked voucher indices by the three observed sets. -/
abbrev fixedSep (i : Fin 30) := ∀ j,observe (wet i)=observe (wet j) → i=j

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
