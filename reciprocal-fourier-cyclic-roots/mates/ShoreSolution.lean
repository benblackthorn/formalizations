module

public import ShoreDefinitions
import RFT31Range
import RFT31PrintedCompactFullConformance

public section

namespace FixedShore
open ShoreData

/-- Every ternary pair through length 44 has finitely many dephased torsion
mates for each shore. At lengths above one, each mate has a bounded common
exponent. Full reciprocal fibres are finite for all 49 named ninth-root classes,
including key 9. -/
theorem allTernaryAndNinth : MateRange.conclusion :=
  Legendre.Kary.Signed.Laurent.FourierNewton.MateRange.fixed_row_range

/-- For the 18 circle orbits the full fibres are finite off a finite
set of unit parameters on each circle. This also holds at torsion parameters
outside the twelfth roots in all 35 presentations, and at every torsion parameter
on the four marked orbits. Read the clauses for key 9 with the preceding theorem. -/
theorem namedPairsAndOrbits : Roster.Fifth.Displayed.Numbered.PrintedCompactFullClauses :=
  open Legendre.Kary.Signed.Laurent.FourierNewton in
  Roster.Fifth.Displayed.Numbered.printed_compact_full_exact_conformance

end FixedShore
