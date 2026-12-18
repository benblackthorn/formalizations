module

public import ConductorDescent.Interval.Small.Eight.Join

/-!
# Lists 139 through 202
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

private theorem run139 : Scanned 139 21 := ⟨by decide +kernel⟩

private theorem run160 : Scanned 160 21 := ⟨by decide +kernel⟩

private theorem run181 : Scanned 181 22 := ⟨by decide +kernel⟩

theorem slice139 : Scanned 139 64 :=
  joinBlocks run139
    (joinBlocks run160
    (run181))

end ConductorDescent.Interval.Small.EightSites
