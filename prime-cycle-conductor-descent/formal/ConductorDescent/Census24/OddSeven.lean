module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 7
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 7. -/
@[expose]
noncomputable def plan7 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 7)

theorem from7 (hc : Criterion 2)
    (he : NoInventory 7 (outputs plan7)) : PureAt 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact inventory (c := plan7) (by decide) (by decide) hc
    (by decide +kernel) he

end ConductorDescent.Census24.OddLabels
