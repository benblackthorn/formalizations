module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 580 through 639
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run580 : Scanned 580 21 := ⟨by decide +kernel⟩

private theorem run601 : Scanned 601 21 := ⟨by decide +kernel⟩

private theorem run622 : Scanned 622 18 := ⟨by decide +kernel⟩

theorem slice580 : Scanned 580 60 :=
  joinBlocks run580
    (joinBlocks run601
    (run622))

end ConductorDescent.Interval.Small.EightSites
