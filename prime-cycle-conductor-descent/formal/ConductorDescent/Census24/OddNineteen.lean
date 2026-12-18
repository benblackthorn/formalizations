module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 19
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 19. -/
@[expose]
noncomputable def plan19 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 19)

theorem from19 (hc : Criterion 2)
    (he : NoInventory 19 (outputs plan19)) : PureAt 19 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact inventory (c := plan19) (by decide) (by decide) hc
    (by decide +kernel) he

end ConductorDescent.Census24.OddLabels
