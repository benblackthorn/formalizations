module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0010112

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test14 : accounts (canonical 14) (survivors 14) = true := by decide +kernel

end ConductorDescent.Interval.Prism
