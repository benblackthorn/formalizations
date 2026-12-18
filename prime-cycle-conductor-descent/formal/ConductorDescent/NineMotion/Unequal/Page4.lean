module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 2287 through 3385

There are 122554 proposed triples, of which 155 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page4 : List (List ℕ) :=
  eval% ((delta% generate) 2287 3386 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
