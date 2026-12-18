module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 403 through 440
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run403 : Scanned 403 1 := ⟨by decide +kernel⟩

private theorem run404 : Scanned 404 10 := ⟨by decide +kernel⟩

private theorem run414 : Scanned 414 10 := ⟨by decide +kernel⟩

private theorem run424 : Scanned 424 7 := ⟨by decide +kernel⟩

private theorem run431 : Scanned 431 10 := ⟨by decide +kernel⟩

theorem slice403 : Scanned 403 38 :=
  joinBlocks run403
    (joinBlocks run404
    (joinBlocks run414
    (joinBlocks run424
    (run431))))

end ConductorDescent.Interval.Small.NineSites
