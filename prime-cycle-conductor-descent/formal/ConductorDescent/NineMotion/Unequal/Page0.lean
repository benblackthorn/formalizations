module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 0 through 178

There are 124377 proposed triples, of which 99 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page0 : List (List ℕ) :=
  eval% ((delta% generate) 0 179 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
