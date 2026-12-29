module

public import Cyc22BalancedLower
import Cyc22BalancedOriginalLabels

/-!
# Exact cardinal of the balanced one-overlap filter on the original masks
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- No assumption on the target count, the other profiles, or the deletion
count is used in this direction. -/
theorem exhaustive (q : C22ProjectiveRoot) : Exhausts q := by
  intro U V p
  exact CyclicLift.labelled p

/-- The count is for the actual forward positive predicate, not for an
unverified list of parameter values. -/
theorem one_count (q : C22ProjectiveRoot) : (balancedOne q).card = 24200 :=
  (one_exact_iff q).mpr (exhaustive q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced
end
