module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 328 through 390
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run328 : Scanned 328 21 := ⟨by decide +kernel⟩

private theorem run349 : Scanned 349 21 := ⟨by decide +kernel⟩

private theorem run370 : Scanned 370 21 := ⟨by decide +kernel⟩

theorem slice328 : Scanned 328 63 :=
  joinBlocks run328
    (joinBlocks run349
    (run370))

end ConductorDescent.Interval.Small.EightSites
