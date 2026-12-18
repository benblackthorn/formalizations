module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 531 through 567
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run531 : Scanned 531 6 := ⟨by decide +kernel⟩

private theorem run537 : Scanned 537 10 := ⟨by decide +kernel⟩

private theorem run547 : Scanned 547 10 := ⟨by decide +kernel⟩

private theorem run557 : Scanned 557 1 := ⟨by decide +kernel⟩

private theorem run558 : Scanned 558 10 := ⟨by decide +kernel⟩

theorem slice531 : Scanned 531 37 :=
  joinBlocks run531
    (joinBlocks run537
    (joinBlocks run547
    (joinBlocks run557
    (run558))))

end ConductorDescent.Interval.Small.NineSites
