module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 3386 through 4700

There are 117775 proposed triples, of which 405 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page5 : List (List ℕ) :=
  eval% ((delta% generate) 3386 4701 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
