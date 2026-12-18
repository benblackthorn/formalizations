module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000011

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test02 : accounts (canonical 2) (survivors 2) = true := by decide +kernel

end ConductorDescent.Interval.Prism
