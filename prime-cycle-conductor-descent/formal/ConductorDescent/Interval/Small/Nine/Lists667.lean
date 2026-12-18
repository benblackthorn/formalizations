module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 667 through 710
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run667 : Scanned 667 8 := ⟨by decide +kernel⟩

private theorem run675 : Scanned 675 10 := ⟨by decide +kernel⟩

private theorem run685 : Scanned 685 7 := ⟨by decide +kernel⟩

private theorem run692 : Scanned 692 10 := ⟨by decide +kernel⟩

private theorem run702 : Scanned 702 9 := ⟨by decide +kernel⟩

theorem slice667 : Scanned 667 44 :=
  joinBlocks run667
    (joinBlocks run675
    (joinBlocks run685
    (joinBlocks run692
    (run702))))

end ConductorDescent.Interval.Small.NineSites
