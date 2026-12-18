module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 266 through 327
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run266 : Scanned 266 20 := ⟨by decide +kernel⟩

private theorem run286 : Scanned 286 21 := ⟨by decide +kernel⟩

private theorem run307 : Scanned 307 21 := ⟨by decide +kernel⟩

theorem slice266 : Scanned 266 62 :=
  joinBlocks run266
    (joinBlocks run286
    (run307))

end ConductorDescent.Interval.Small.EightSites
