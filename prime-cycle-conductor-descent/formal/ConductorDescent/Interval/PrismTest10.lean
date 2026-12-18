module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001121

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test10 : accounts (canonical 10) (survivors 10) = true := by decide +kernel

end ConductorDescent.Interval.Prism
