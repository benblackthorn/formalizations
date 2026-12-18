module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 3
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 3. -/
@[expose]
noncomputable def plan3 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 3)

theorem from3 (hc : Criterion 2)
    (he : NoInventory 3 (outputs plan3)) : PureAt 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact inventory (c := plan3) (by decide) (by decide) hc
    (by decide +kernel) he

end ConductorDescent.Census24.OddLabels
