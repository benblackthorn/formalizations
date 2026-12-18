module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 23
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The palette and inventory checks at multiplier 23. -/
@[expose]
noncomputable def plan23 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 23)

private theorem first :
    family 23 (plan23.1.take 9) (plan23.2.2.take 9) = true := by decide +kernel

private theorem last :
    family 23 (plan23.1.drop 9) (plan23.2.2.drop 9) = true := by decide +kernel

private theorem verified : accepts 23 plan23 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 9 first last⟩

theorem from23 (hc : Criterion 2)
    (he : NoInventory 23 (outputs plan23)) : PureAt 23 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact inventory (c := plan23) (by decide) (by decide) hc verified
    he

end ConductorDescent.Census24.OddLabels
