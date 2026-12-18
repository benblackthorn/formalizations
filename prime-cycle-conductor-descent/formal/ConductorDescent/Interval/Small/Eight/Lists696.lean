module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 696 through 717
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run696 : Scanned 696 20 := ⟨by decide +kernel⟩

private theorem run716 : Scanned 716 2 := ⟨by decide +kernel⟩

theorem slice696 : Scanned 696 22 :=
  joinBlocks run696
    (run716)

end ConductorDescent.Interval.Small.EightSites
