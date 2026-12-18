module

public import ConductorDescent.Census24.OddPlanProposal

/-!
# Inventory reduction at multiplier 53
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

private noncomputable def plan53 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 53)

theorem pure53 (hc : Criterion 2) : PureAt 53 := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact no_inventory (c := plan53) (by decide) (by decide) hc
    (by decide +kernel) (by decide +kernel)

end ConductorDescent.Census24.OddLabels
