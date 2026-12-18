module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 17
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 17. -/
@[expose]
noncomputable def plan17 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 17)

theorem from17 (hc : Criterion 2)
    (he : NoInventory 17 (outputs plan17)) : PureAt 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact inventory (c := plan17) (by decide) (by decide) hc
    (by decide +kernel) he

end ConductorDescent.Census24.OddLabels
