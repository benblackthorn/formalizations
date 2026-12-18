module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 29
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 29. -/
@[expose]
noncomputable def plan29 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 29)

private theorem first :
    family 29 (plan29.1.take 9) (plan29.2.2.take 9) = true := by decide +kernel

private theorem last :
    family 29 (plan29.1.drop 9) (plan29.2.2.drop 9) = true := by decide +kernel

private theorem verified : accepts 29 plan29 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 9 first last⟩

theorem from29 (hc : Criterion 2)
    (he : NoInventory 29 (outputs plan29)) : PureAt 29 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact inventory (c := plan29) (by decide) (by decide) hc verified
    he

end ConductorDescent.Census24.OddLabels
