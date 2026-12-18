module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 270 through 314
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run270 : Scanned 270 8 := ⟨by decide +kernel⟩

private theorem run278 : Scanned 278 10 := ⟨by decide +kernel⟩

private theorem run288 : Scanned 288 8 := ⟨by decide +kernel⟩

private theorem run296 : Scanned 296 10 := ⟨by decide +kernel⟩

private theorem run306 : Scanned 306 9 := ⟨by decide +kernel⟩

theorem slice270 : Scanned 270 45 :=
  joinBlocks run270
    (joinBlocks run278
    (joinBlocks run288
    (joinBlocks run296
    (run306))))

end ConductorDescent.Interval.Small.NineSites
