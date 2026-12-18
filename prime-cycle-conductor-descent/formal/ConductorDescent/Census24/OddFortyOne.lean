module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 41
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

private noncomputable def plan41 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 41)

private theorem first :
    family 41 (plan41.1.take 4) (plan41.2.2.take 4) = true := by decide +kernel

private theorem last :
    family 41 (plan41.1.drop 4) (plan41.2.2.drop 4) = true := by decide +kernel

private theorem verified : accepts 41 plan41 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 4 first last⟩

theorem pure41 (hc : Criterion 2) : PureAt 41 := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact no_inventory (c := plan41) (by decide) (by decide) hc verified
    (by decide +kernel)

end ConductorDescent.Census24.OddLabels
