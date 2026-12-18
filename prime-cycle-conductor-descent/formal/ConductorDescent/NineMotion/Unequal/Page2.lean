module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 357 through 1321

There are 122111 proposed triples, of which 206 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page2 : List (List ℕ) :=
  eval% ((delta% generate) 357 1322 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
