module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 25 through 74
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run25 : Scanned 25 9 := ⟨by decide +kernel⟩

private theorem run34 : Scanned 34 20 := ⟨by decide +kernel⟩

private theorem run54 : Scanned 54 21 := ⟨by decide +kernel⟩

theorem slice25 : Scanned 25 50 :=
  joinBlocks run25
    (joinBlocks run34
    (run54))

end ConductorDescent.Interval.Small.EightSites
