module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 230 through 269
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run230 : Scanned 230 10 := ⟨by decide +kernel⟩

private theorem run240 : Scanned 240 9 := ⟨by decide +kernel⟩

private theorem run249 : Scanned 249 1 := ⟨by decide +kernel⟩

private theorem run250 : Scanned 250 10 := ⟨by decide +kernel⟩

private theorem run260 : Scanned 260 10 := ⟨by decide +kernel⟩

theorem slice230 : Scanned 230 40 :=
  joinBlocks run230
    (joinBlocks run240
    (joinBlocks run249
    (joinBlocks run250
    (run260))))

end ConductorDescent.Interval.Small.NineSites
