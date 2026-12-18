module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 640 through 695
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run640 : Scanned 640 22 := ⟨by decide +kernel⟩

private theorem run662 : Scanned 662 16 := ⟨by decide +kernel⟩

private theorem run678 : Scanned 678 18 := ⟨by decide +kernel⟩

theorem slice640 : Scanned 640 56 :=
  joinBlocks run640
    (joinBlocks run662
    (run678))

end ConductorDescent.Interval.Small.EightSites
