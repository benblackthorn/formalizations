module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 0 through 24
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run0 : Scanned 0 7 := ⟨by decide +kernel⟩

private theorem run7 : Scanned 7 9 := ⟨by decide +kernel⟩

private theorem run16 : Scanned 16 9 := ⟨by decide +kernel⟩

theorem slice0 : Scanned 0 25 :=
  joinBlocks run0
    (joinBlocks run7
    (run16))

end ConductorDescent.Interval.Small.EightSites
