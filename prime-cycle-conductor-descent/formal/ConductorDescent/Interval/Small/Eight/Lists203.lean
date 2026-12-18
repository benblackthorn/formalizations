module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 203 through 265
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run203 : Scanned 203 21 := ⟨by decide +kernel⟩

private theorem run224 : Scanned 224 21 := ⟨by decide +kernel⟩

private theorem run245 : Scanned 245 21 := ⟨by decide +kernel⟩

theorem slice203 : Scanned 203 63 :=
  joinBlocks run203
    (joinBlocks run224
    (run245))

end ConductorDescent.Interval.Small.EightSites
