module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 315 through 358
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run315 : Scanned 315 8 := ⟨by decide +kernel⟩

private theorem run323 : Scanned 323 10 := ⟨by decide +kernel⟩

private theorem run333 : Scanned 333 8 := ⟨by decide +kernel⟩

private theorem run341 : Scanned 341 10 := ⟨by decide +kernel⟩

private theorem run351 : Scanned 351 8 := ⟨by decide +kernel⟩

theorem slice315 : Scanned 315 44 :=
  joinBlocks run315
    (joinBlocks run323
    (joinBlocks run333
    (joinBlocks run341
    (run351))))

end ConductorDescent.Interval.Small.NineSites
