module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 487 through 530
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run487 : Scanned 487 8 := ⟨by decide +kernel⟩

private theorem run495 : Scanned 495 10 := ⟨by decide +kernel⟩

private theorem run505 : Scanned 505 8 := ⟨by decide +kernel⟩

private theorem run513 : Scanned 513 8 := ⟨by decide +kernel⟩

private theorem run521 : Scanned 521 10 := ⟨by decide +kernel⟩

theorem slice487 : Scanned 487 44 :=
  joinBlocks run487
    (joinBlocks run495
    (joinBlocks run505
    (joinBlocks run513
    (run521))))

end ConductorDescent.Interval.Small.NineSites
