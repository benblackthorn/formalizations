module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001212

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test12 : accounts (canonical 12) (survivors 12) = true := by decide +kernel

end ConductorDescent.Interval.Prism
