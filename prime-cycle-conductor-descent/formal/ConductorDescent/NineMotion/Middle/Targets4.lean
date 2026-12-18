module

public import ConductorDescent.NineMotion.Middle.Charges

/-!
# All weighted tests when the first mask has size 4
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

/-- Weighted targets for a first mask of size four, verified against all catalogue entries. -/
@[expose] def targets4 : List ℕ :=
  eval% ((delta% suggest) (delta% Catalogue.entries) 4)

theorem verified4 : required 4 113 = targets4 := by decide +kernel

end ConductorDescent.NineMotion.Middle.Pairs
