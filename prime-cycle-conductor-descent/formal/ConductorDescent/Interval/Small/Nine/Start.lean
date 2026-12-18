module

public import ConductorDescent.Interval.Small.Nine.Test

/-!
# The first lists and the unrotated pentagons
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

theorem start : testBlock 0 8 = true := by decide +kernel

theorem remainder : testBlock 8 8 = true := by decide +kernel

theorem pentagons : testBlock 16 1 = true := by decide +kernel

end ConductorDescent.Interval.Small.NineSites
