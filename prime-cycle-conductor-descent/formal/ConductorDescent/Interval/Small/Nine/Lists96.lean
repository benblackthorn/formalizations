module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 96 through 141
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run96 : Scanned 96 10 := ⟨by decide +kernel⟩

private theorem run106 : Scanned 106 10 := ⟨by decide +kernel⟩

private theorem run116 : Scanned 116 8 := ⟨by decide +kernel⟩

private theorem run124 : Scanned 124 10 := ⟨by decide +kernel⟩

private theorem run134 : Scanned 134 8 := ⟨by decide +kernel⟩

theorem slice96 : Scanned 96 46 :=
  joinBlocks run96
    (joinBlocks run106
    (joinBlocks run116
    (joinBlocks run124
    (run134))))

end ConductorDescent.Interval.Small.NineSites
