module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 1322 through 2286

There are 120441 proposed triples, of which 180 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page3 : List (List ℕ) :=
  eval% ((delta% generate) 1322 2287 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
