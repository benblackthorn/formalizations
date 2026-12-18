module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 47
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

private noncomputable def plan47 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 47)

private theorem first :
    family 47 (plan47.1.take 4) (plan47.2.2.take 4) = true := by decide +kernel

private theorem last :
    family 47 (plan47.1.drop 4) (plan47.2.2.drop 4) = true := by decide +kernel

private theorem verified : accepts 47 plan47 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 4 first last⟩

theorem pure47 (hc : Criterion 2) : PureAt 47 := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact no_inventory (c := plan47) (by decide) (by decide) hc verified
    (by decide +kernel)

end ConductorDescent.Census24.OddLabels
