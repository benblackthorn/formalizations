module

public import ConductorDescent.Census24.OddQuarterSevenA

/-!
# Joining the four-column comparisons at multiplier 7

The 13020 refinements give an empty report.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridSeven

theorem quarters_checked : Scan.Window (schedule.second rows).test
    0 (2^72) 13020 [] := by
  have h := quarter1.join quarter2 (by decide) (by decide)
  exact h

end Parity.GridSeven

end ConductorDescent.Census24.OddLabels
