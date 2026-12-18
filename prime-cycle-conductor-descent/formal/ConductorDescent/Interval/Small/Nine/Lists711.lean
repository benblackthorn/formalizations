module

public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Lists 711 through 749
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

private theorem run711 : Scanned 711 1 := ⟨by decide +kernel⟩

private theorem run712 : Scanned 712 10 := ⟨by decide +kernel⟩

private theorem run722 : Scanned 722 10 := ⟨by decide +kernel⟩

private theorem run732 : Scanned 732 8 := ⟨by decide +kernel⟩

private theorem run740 : Scanned 740 10 := ⟨by decide +kernel⟩

theorem slice711 : Scanned 711 39 :=
  joinBlocks run711
    (joinBlocks run712
    (joinBlocks run722
    (joinBlocks run732
    (run740))))

end ConductorDescent.Interval.Small.NineSites
