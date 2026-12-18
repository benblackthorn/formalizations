module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 17 through 57
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run17 : Scanned 17 10 := ⟨by decide +kernel⟩

private theorem run27 : Scanned 27 10 := ⟨by decide +kernel⟩

private theorem run37 : Scanned 37 1 := ⟨by decide +kernel⟩

private theorem run38 : Scanned 38 10 := ⟨by decide +kernel⟩

private theorem run48 : Scanned 48 10 := ⟨by decide +kernel⟩

theorem slice17 : Scanned 17 41 :=
  joinBlocks run17
    (joinBlocks run27
    (joinBlocks run37
    (joinBlocks run38
    (run48))))

end ConductorDescent.Interval.Small.NineSites
