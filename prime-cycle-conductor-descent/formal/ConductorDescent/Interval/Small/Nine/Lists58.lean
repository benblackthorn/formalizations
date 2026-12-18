module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 58 through 95
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run58 : Scanned 58 10 := ⟨by decide +kernel⟩

private theorem run68 : Scanned 68 10 := ⟨by decide +kernel⟩

private theorem run78 : Scanned 78 10 := ⟨by decide +kernel⟩

private theorem run88 : Scanned 88 7 := ⟨by decide +kernel⟩

private theorem run95 : Scanned 95 1 := ⟨by decide +kernel⟩

theorem slice58 : Scanned 58 38 :=
  joinBlocks run58
    (joinBlocks run68
    (joinBlocks run78
    (joinBlocks run88
    (run95))))

end ConductorDescent.Interval.Small.NineSites
