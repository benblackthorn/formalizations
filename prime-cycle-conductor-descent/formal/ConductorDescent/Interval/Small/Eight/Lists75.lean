module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 75 through 138
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run75 : Scanned 75 22 := ⟨by decide +kernel⟩

private theorem run97 : Scanned 97 21 := ⟨by decide +kernel⟩

private theorem run118 : Scanned 118 21 := ⟨by decide +kernel⟩

theorem slice75 : Scanned 75 64 :=
  joinBlocks run75
    (joinBlocks run97
    (run118))

end ConductorDescent.Interval.Small.EightSites
