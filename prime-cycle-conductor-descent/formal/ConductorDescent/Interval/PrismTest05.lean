module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000112

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test05 : accounts (canonical 5) (survivors 5) = true := by decide +kernel

end ConductorDescent.Interval.Prism
