module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 359 through 402
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run359 : Scanned 359 8 := ⟨by decide +kernel⟩

private theorem run367 : Scanned 367 10 := ⟨by decide +kernel⟩

private theorem run377 : Scanned 377 7 := ⟨by decide +kernel⟩

private theorem run384 : Scanned 384 10 := ⟨by decide +kernel⟩

private theorem run394 : Scanned 394 9 := ⟨by decide +kernel⟩

theorem slice359 : Scanned 359 44 :=
  joinBlocks run359
    (joinBlocks run367
    (joinBlocks run377
    (joinBlocks run384
    (run394))))

end ConductorDescent.Interval.Small.NineSites
