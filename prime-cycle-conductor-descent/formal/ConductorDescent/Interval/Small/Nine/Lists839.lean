module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 839 through 876
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run839 : Scanned 839 5 := ⟨by decide +kernel⟩

private theorem run844 : Scanned 844 3 := ⟨by decide +kernel⟩

private theorem run847 : Scanned 847 10 := ⟨by decide +kernel⟩

private theorem run857 : Scanned 857 10 := ⟨by decide +kernel⟩

private theorem run867 : Scanned 867 10 := ⟨by decide +kernel⟩

theorem slice839 : Scanned 839 38 :=
  joinBlocks run839
    (joinBlocks run844
    (joinBlocks run847
    (joinBlocks run857
    (run867))))

end ConductorDescent.Interval.Small.NineSites
