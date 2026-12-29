module

public import Cyc22ActualCentralResidualCorank
public import Cyc22SquareSlack
public import Cyc22LengthTerms

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace HistoricalWeight

open Cyc22.LengthInterface (subFourier)

/-- Same subtypes, same root and same power, entry for entry. -/
theorem same_minor (q : C22ProjectiveRoot) (U V : Shore) :
    c22OrderedFourierMinor q U V = subFourier q.val U V := by
  apply Matrix.ext
  intro i j
  rw [c22OrderedFourierMinor_entry]; rfl

theorem same_rank (q : C22ProjectiveRoot) (U V : Shore) :
    (c22OrderedFourierMinor q U V).rank = (subFourier q.val U V).rank := by
  exact congrArg Matrix.rank (same_minor q U V)

end HistoricalWeight

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
