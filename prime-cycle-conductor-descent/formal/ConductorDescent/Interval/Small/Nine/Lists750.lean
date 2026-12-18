module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 750 through 794
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run750 : Scanned 750 8 := ⟨by decide +kernel⟩

private theorem run758 : Scanned 758 10 := ⟨by decide +kernel⟩

private theorem run768 : Scanned 768 9 := ⟨by decide +kernel⟩

private theorem run777 : Scanned 777 8 := ⟨by decide +kernel⟩

private theorem run785 : Scanned 785 10 := ⟨by decide +kernel⟩

theorem slice750 : Scanned 750 45 :=
  joinBlocks run750
    (joinBlocks run758
    (joinBlocks run768
    (joinBlocks run777
    (run785))))

end ConductorDescent.Interval.Small.NineSites
