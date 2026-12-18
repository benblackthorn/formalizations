module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 441 through 486
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run441 : Scanned 441 8 := ⟨by decide +kernel⟩

private theorem run449 : Scanned 449 10 := ⟨by decide +kernel⟩

private theorem run459 : Scanned 459 10 := ⟨by decide +kernel⟩

private theorem run469 : Scanned 469 8 := ⟨by decide +kernel⟩

private theorem run477 : Scanned 477 10 := ⟨by decide +kernel⟩

theorem slice441 : Scanned 441 46 :=
  joinBlocks run441
    (joinBlocks run449
    (joinBlocks run459
    (joinBlocks run469
    (run477))))

end ConductorDescent.Interval.Small.NineSites
