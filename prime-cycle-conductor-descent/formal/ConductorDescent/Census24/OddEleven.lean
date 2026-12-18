module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 11
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 11. -/
@[expose]
noncomputable def plan11 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 11)

theorem from11 (hc : Criterion 2)
    (he : NoInventory 11 (outputs plan11)) : PureAt 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact inventory (c := plan11) (by decide) (by decide) hc
    (by decide +kernel) he

end ConductorDescent.Census24.OddLabels
