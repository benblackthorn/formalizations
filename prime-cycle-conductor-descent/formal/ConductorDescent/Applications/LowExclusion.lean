module

public import ConductorDescent.Applications.LowEndpoint
import ConductorDescent.Applications.LowAt0
import ConductorDescent.Applications.LowAt4694
import ConductorDescent.Applications.LowAt6537
import ConductorDescent.Applications.LowAt10521
import ConductorDescent.Applications.LowAt18729
import ConductorDescent.Applications.LowAt21894
import ConductorDescent.Applications.LowAt23122
import ConductorDescent.Applications.LowAt26729
import ConductorDescent.Applications.LowAt38058
import ConductorDescent.Applications.LowAt42406
import ConductorDescent.Applications.LowAt88410

/-!
# The modular comparison at nineteen

The intervals cover all eighteen-bit signatures. Their contributions
sum to 632,215,584, the full bound for wide rows after centring.
-/

public section

namespace ConductorDescent

open Nineteen.Low.Check

/-- Every modular comparison at length nineteen uses at most two digits per row. -/
theorem binary_support_at_nineteen : BinarySupport (CyclicTime 19) := by
  have h := interval_88410.join endpoint
  have h := interval_42406.join h
  have h := interval_38058.join h
  have h := interval_26729.join h
  have h := interval_23122.join h
  have h := interval_21894.join h
  have h := interval_18729.join h
  have h := interval_10521.join h
  have h := interval_6537.join h
  have h := interval_4694.join h
  have h := interval_0.join h
  exact h.binary

end ConductorDescent
