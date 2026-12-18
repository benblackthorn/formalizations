module

import ConductorDescent.Census24.OddEighthThreeA
import ConductorDescent.Census24.OddEighthThreeB
import ConductorDescent.Census24.OddEighthThreeC
public import ConductorDescent.Census24.OddEighthThreeD

/-!
# Joining the eight-column comparisons at multiplier 3

The 62672 refinements give an empty report.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

theorem eighths_checked : Scan.Window (schedule.third quarters).test
    0 (2^96) 62672 [] := by
  have h := eighth9.join eighth10 (by decide) (by decide)
  have h := eighth8.join h (by decide) (by decide)
  have h := eighth7.join h (by decide) (by decide)
  have h := eighth6.join h (by decide) (by decide)
  have h := eighth5.join h (by decide) (by decide)
  have h := eighth4.join h (by decide) (by decide)
  have h := eighth3.join h (by decide) (by decide)
  have h := eighth2.join h (by decide) (by decide)
  have h := eighth1.join h (by decide) (by decide)
  exact h

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
