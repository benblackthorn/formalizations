module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000121

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test06 : accounts (canonical 6) (survivors 6) = true := by decide +kernel

end ConductorDescent.Interval.Prism
