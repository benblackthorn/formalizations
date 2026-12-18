module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000012

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test03 : accounts (canonical 3) (survivors 3) = true := by decide +kernel

end ConductorDescent.Interval.Prism
