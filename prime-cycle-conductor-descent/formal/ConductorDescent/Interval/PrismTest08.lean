module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001012

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test08 : accounts (canonical 8) (survivors 8) = true := by decide +kernel

end ConductorDescent.Interval.Prism
