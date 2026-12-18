module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 391 through 453
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run391 : Scanned 391 21 := ⟨by decide +kernel⟩

private theorem run412 : Scanned 412 21 := ⟨by decide +kernel⟩

private theorem run433 : Scanned 433 21 := ⟨by decide +kernel⟩

theorem slice391 : Scanned 391 63 :=
  joinBlocks run391
    (joinBlocks run412
    (run433))

end ConductorDescent.Interval.Small.EightSites
