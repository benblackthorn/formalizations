module

public import ConductorDescent.NineMotion.Unequal.Normalize

/-!
# Reduction to the interior comparison

The two-against-four distribution is impossible, so only
the interior case can obstruct stabilization.
-/

public section

namespace ConductorDescent.NineMotion

theorem fixed_of_interior (h : ¬ InteriorComparison) : StableFrom 2 :=
  fixed_of_two_four Unequal.impossible h

end ConductorDescent.NineMotion
