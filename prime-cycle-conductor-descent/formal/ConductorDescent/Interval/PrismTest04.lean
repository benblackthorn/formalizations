module

public import ConductorDescent.Interval.PrismCodes

/-!
# Mask pairs at the centre pattern 0000111

Test both traces for every pair with the required sum of squares.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem test04 : accounts (canonical 4) (survivors 4) = true := by decide +kernel

end ConductorDescent.Interval.Prism
