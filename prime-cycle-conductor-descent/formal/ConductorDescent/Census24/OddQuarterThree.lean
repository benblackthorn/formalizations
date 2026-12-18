module

import ConductorDescent.Census24.OddQuarterThreeA
public import ConductorDescent.Census24.OddQuarterThreeB
import ConductorDescent.Census24.OddQuarterThreeC

/-!
# Joining the four-column comparisons at multiplier 3

The 60326 refinements give 50 records for the final comparison.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

/-- All four-column records for the final refinement. -/
@[expose]
noncomputable def quarters : List ℕ :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows) 0 (2^64)).2.1

theorem quarters_checked : Scan.Window (schedule.second rows).test
    0 (2^64) 60326 quarters := by
  have h := quarter8.join quarter9 (by decide) (by decide)
  have h := quarter7.join h (by decide) (by decide)
  have h := quarter6.join h (by decide) (by decide)
  have h := quarter5.join h (by decide) (by decide)
  have h := quarter4.join h (by decide) (by decide)
  have h := quarter3.join h (by decide) (by decide)
  have h := quarter2.join h (by decide) (by decide)
  have h := quarter1.join h (by decide) (by decide)
  have e : quarterBank3.2.1 ++ quarterBank6.2.1 = quarters := by
    decide +kernel
  rw [← e]
  simpa only [List.nil_append, List.append_nil] using h

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
