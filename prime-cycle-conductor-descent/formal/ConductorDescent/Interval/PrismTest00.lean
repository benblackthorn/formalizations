module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000000

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test00 : accounts (canonical 0) (survivors 0) = true := by decide +kernel

end ConductorDescent.Interval.Prism
