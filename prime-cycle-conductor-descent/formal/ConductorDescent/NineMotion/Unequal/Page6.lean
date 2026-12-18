module

public import ConductorDescent.NineMotion.Unequal.Generator

/-!
# Large products from hole indices 4701 through 4913

There are 103994 proposed triples, of which 48 meet the mass bound.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

/-- Proposed membership columns, ordered by mass test and masks. -/
@[expose]
def page6 : List (List ℕ) :=
  eval% ((delta% generate) 4701 4914 (delta% Twin.table).1 (delta% missingMasks))

end ConductorDescent.NineMotion.Unequal
