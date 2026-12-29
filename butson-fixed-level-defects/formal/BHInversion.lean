module

public import BHInversionStatement

import BHInversionCycles
import BHInversionSlopes

public section

namespace Butson.Secant

/-- The inversion return and secant ratios have the stated counts at every centre. -/
theorem inversion_counts : InversionCounts := by
  intro p inst hp
  exact ⟨inversion_cycles_zero, inversion_index_zero hp, fun _ hc =>
    ⟨inversion_cycles_ne hp hc, inversion_index_ne hp hc⟩⟩

end Butson.Secant
