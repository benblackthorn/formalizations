module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0001011

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test07 : accounts (canonical 7) (survivors 7) = true := by decide +kernel

end ConductorDescent.Interval.Prism
