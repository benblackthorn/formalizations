module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 877 through 886
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run877 : Scanned 877 9 := ⟨by decide +kernel⟩

private theorem run886 : Scanned 886 1 := ⟨by decide +kernel⟩

theorem slice877 : Scanned 877 10 :=
  joinBlocks run877
    (run886)

end ConductorDescent.Interval.Small.NineSites
