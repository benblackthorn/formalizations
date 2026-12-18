module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 31
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

private noncomputable def plan31 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 31)

private theorem first :
    family 31 (plan31.1.take 9) (plan31.2.2.take 9) = true := by decide +kernel

private theorem last :
    family 31 (plan31.1.drop 9) (plan31.2.2.drop 9) = true := by decide +kernel

private theorem verified : accepts 31 plan31 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 9 first last⟩

theorem pure31 (hc : Criterion 2) : PureAt 31 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact no_inventory (c := plan31) (by decide) (by decide) hc verified
    (by decide +kernel)

end ConductorDescent.Census24.OddLabels
