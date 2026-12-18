module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 517 through 579
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run517 : Scanned 517 21 := ⟨by decide +kernel⟩

private theorem run538 : Scanned 538 21 := ⟨by decide +kernel⟩

private theorem run559 : Scanned 559 21 := ⟨by decide +kernel⟩

theorem slice517 : Scanned 517 63 :=
  joinBlocks run517
    (joinBlocks run538
    (run559))

end ConductorDescent.Interval.Small.EightSites
