module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 795 through 838
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run795 : Scanned 795 8 := ⟨by decide +kernel⟩

private theorem run803 : Scanned 803 10 := ⟨by decide +kernel⟩

private theorem run813 : Scanned 813 8 := ⟨by decide +kernel⟩

private theorem run821 : Scanned 821 8 := ⟨by decide +kernel⟩

private theorem run829 : Scanned 829 10 := ⟨by decide +kernel⟩

theorem slice795 : Scanned 795 44 :=
  joinBlocks run795
    (joinBlocks run803
    (joinBlocks run813
    (joinBlocks run821
    (run829))))

end ConductorDescent.Interval.Small.NineSites
