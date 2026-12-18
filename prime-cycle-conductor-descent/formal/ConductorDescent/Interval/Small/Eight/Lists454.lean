module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 454 through 516
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run454 : Scanned 454 21 := ⟨by decide +kernel⟩

private theorem run475 : Scanned 475 21 := ⟨by decide +kernel⟩

private theorem run496 : Scanned 496 21 := ⟨by decide +kernel⟩

theorem slice454 : Scanned 454 63 :=
  joinBlocks run454
    (joinBlocks run475
    (run496))

end ConductorDescent.Interval.Small.EightSites
