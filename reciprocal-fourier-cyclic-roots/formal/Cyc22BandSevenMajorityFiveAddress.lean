module

public import Cyc22BandSevenMajorityFiveColumns

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

/-- The address is joint: the row indices are not used independently
of the two ordered column layers. -/
@[expose] def address : Fin 30 → Fin 35 × Fin 462 :=
  ![(0,27),(1,27),(1,47),(3,27),(4,27),(7,47),(8,47),(11,67),
    (12,27),(13,47),(14,47),(15,67),(17,27),(18,47),(19,27),(20,27),
    (21,47),(22,235),(22,333),(29,60),(32,60),(33,47),(34,220),(34,275),
    (34,277),(34,279),(34,298),(34,318),(34,334),(34,423)]

/-- Occurrence of a column and row pair in the majority-five address list. -/
abbrev Has (k : Fin 35) (r : Fin 462) : Prop := ∃ l, address l = (k,r)

/-- Row exponents at the majority-five address. -/
abbrev A (l : Fin 30) := rowExponents (address l).2
/-- Column tuple at the majority-five address. -/
abbrev B (l : Fin 30) := columns (address l).1

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
