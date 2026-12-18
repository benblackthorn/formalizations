module

public import ConductorDescent.Applications.ArcData

/-!
# The parity reports

Collect the codes still needed for the next resolution.
The equality with the concatenation of all certified reports
will be checked after the individual windows.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Proposed reports by window. -/
@[expose]
noncomputable def reports : List (List ℕ) :=
  reduceProj% ((delta% windows).2)

end ConductorDescent.Pentagon.Parity
