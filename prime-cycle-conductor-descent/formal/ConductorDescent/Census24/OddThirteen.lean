module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 13
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 13. -/
@[expose]
noncomputable def plan13 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 13)

theorem from13 (hc : Criterion 2)
    (he : NoInventory 13 (outputs plan13)) : PureAt 13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact inventory (c := plan13) (by decide) (by decide) hc
    (by decide +kernel) he

end ConductorDescent.Census24.OddLabels
