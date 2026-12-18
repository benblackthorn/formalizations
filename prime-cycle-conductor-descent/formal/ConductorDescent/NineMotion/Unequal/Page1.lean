module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 179 through 356

There are 125291 proposed triples, of which 288 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page1 : List (List ℕ) :=
  eval% ((delta% generate) 179 357 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
