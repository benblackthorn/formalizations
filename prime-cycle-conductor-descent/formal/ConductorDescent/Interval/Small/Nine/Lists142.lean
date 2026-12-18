module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 142 through 186
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run142 : Scanned 142 10 := ⟨by decide +kernel⟩

private theorem run152 : Scanned 152 9 := ⟨by decide +kernel⟩

private theorem run161 : Scanned 161 8 := ⟨by decide +kernel⟩

private theorem run169 : Scanned 169 10 := ⟨by decide +kernel⟩

private theorem run179 : Scanned 179 8 := ⟨by decide +kernel⟩

theorem slice142 : Scanned 142 45 :=
  joinBlocks run142
    (joinBlocks run152
    (joinBlocks run161
    (joinBlocks run169
    (run179))))

end ConductorDescent.Interval.Small.NineSites
