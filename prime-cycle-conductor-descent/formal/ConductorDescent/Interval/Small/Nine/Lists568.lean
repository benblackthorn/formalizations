module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 568 through 613
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run568 : Scanned 568 10 := ⟨by decide +kernel⟩

private theorem run578 : Scanned 578 8 := ⟨by decide +kernel⟩

private theorem run586 : Scanned 586 10 := ⟨by decide +kernel⟩

private theorem run596 : Scanned 596 8 := ⟨by decide +kernel⟩

private theorem run604 : Scanned 604 10 := ⟨by decide +kernel⟩

theorem slice568 : Scanned 568 46 :=
  joinBlocks run568
    (joinBlocks run578
    (joinBlocks run586
    (joinBlocks run596
    (run604))))

end ConductorDescent.Interval.Small.NineSites
