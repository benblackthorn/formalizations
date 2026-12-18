module

public import ConductorDescent.Applications.DigitSystems

/-!
# Sizes of the two odd masks

The two masks at an address need at least twenty-five
sites in all, counting sites in different rows separately.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

open DigitCheck

private theorem checked : ∀ i : Fin 327,
    25 ≤ (leftMask i.val).card + (rightMask i.val).card := by decide +kernel

theorem odd_bound {n : ℕ} (hn : n < 327) :
    25 ≤ (leftMask n).card + (rightMask n).card := checked ⟨n, hn⟩

end ConductorDescent.MinimalMotion
