module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 614 through 666
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run614 : Scanned 614 9 := ⟨by decide +kernel⟩

private theorem run623 : Scanned 623 8 := ⟨by decide +kernel⟩

private theorem run631 : Scanned 631 10 := ⟨by decide +kernel⟩

private theorem run641 : Scanned 641 8 := ⟨by decide +kernel⟩

private theorem run649 : Scanned 649 10 := ⟨by decide +kernel⟩

private theorem run659 : Scanned 659 8 := ⟨by decide +kernel⟩

theorem slice614 : Scanned 614 53 :=
  joinBlocks run614
    (joinBlocks run623
    (joinBlocks run631
    (joinBlocks run641
    (joinBlocks run649
    (run659)))))

end ConductorDescent.Interval.Small.NineSites
