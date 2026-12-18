module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 187 through 229
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run187 : Scanned 187 10 := ⟨by decide +kernel⟩

private theorem run197 : Scanned 197 8 := ⟨by decide +kernel⟩

private theorem run205 : Scanned 205 8 := ⟨by decide +kernel⟩

private theorem run213 : Scanned 213 10 := ⟨by decide +kernel⟩

private theorem run223 : Scanned 223 7 := ⟨by decide +kernel⟩

theorem slice187 : Scanned 187 43 :=
  joinBlocks run187
    (joinBlocks run197
    (joinBlocks run205
    (joinBlocks run213
    (run223))))

end ConductorDescent.Interval.Small.NineSites
