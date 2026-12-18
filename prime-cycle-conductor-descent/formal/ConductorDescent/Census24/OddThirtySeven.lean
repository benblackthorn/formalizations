module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 37
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 37. -/
@[expose]
noncomputable def plan37 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 37)

private theorem first :
    family 37 (plan37.1.take 4) (plan37.2.2.take 4) = true := by decide +kernel

private theorem last :
    family 37 (plan37.1.drop 4) (plan37.2.2.drop 4) = true := by decide +kernel

private theorem verified : accepts 37 plan37 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 4 first last⟩

theorem from37 (hc : Criterion 2)
    (he : NoInventory 37 (outputs plan37)) : PureAt 37 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact inventory (c := plan37) (by decide) (by decide) hc verified
    he

end ConductorDescent.Census24.OddLabels
