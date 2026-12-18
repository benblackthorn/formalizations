module

import ConductorDescent.Applications.NativeLevel0M0
import ConductorDescent.Applications.NativeLevel1M0
import ConductorDescent.Applications.NativeLevel1M1
import ConductorDescent.Applications.NativeLevel1M2
import ConductorDescent.Applications.NativeLevel1M3
import ConductorDescent.Applications.NativeLevel1M4
import ConductorDescent.Applications.NativeLevel1M5
public import ConductorDescent.Applications.NativeLevel1M7
import ConductorDescent.Applications.NativeLevel1M10
import ConductorDescent.Applications.NativeLevel1M11
import ConductorDescent.Applications.NativeLevel1M13

/-!
# The native exclusion at nineteen

The eleven levels have distinct first moments. Their weights sum to
3,216,213,000, exhausting all words after centring the zero class.
-/

public section

namespace ConductorDescent

open Nineteen Nineteen.Columns

/-- No native quintic pair on the cyclic group of order nineteen. -/
theorem no_native_at_nineteen :
    ¬ ∃ e f : CyclicTime 19 → Fin 5, FlatCounts e f 4 := by
  have h := level_1_11.cons level_1_13 (by decide)
  have h := level_1_10.cons h (by decide)
  have h := level_1_7.cons h (by decide)
  have h := level_1_5.cons h (by decide)
  have h := level_1_4.cons h (by decide)
  have h := level_1_3.cons h (by decide)
  have h := level_1_2.cons h (by decide)
  have h := level_1_1.cons h (by decide)
  have h := level_1_0.cons h (by decide)
  have h := level_0_0.cons h (by decide)
  exact no_native_of_roster h.roster

end ConductorDescent
