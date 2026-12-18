module

public import ConductorDescent.Census24.OddChunks

/-!
# Inventory reduction at multiplier 43
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

private noncomputable def plan43 : Plan :=
  eval% ((delta% planProposal) (delta% signProposal) (delta% screenProposal)
    (delta% localProposal) (delta% tableProposal) 43)

private theorem first :
    family 43 (plan43.1.take 4) (plan43.2.2.take 4) = true := by decide +kernel

private theorem last :
    family 43 (plan43.1.drop 4) (plan43.2.2.drop 4) = true := by decide +kernel

private theorem verified : accepts 43 plan43 = true := by
  rw [accepts, Bool.and_eq_true]
  exact ⟨by decide +kernel, family_split 4 first last⟩

theorem pure43 (hc : Criterion 2) : PureAt 43 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact no_inventory (c := plan43) (by decide) (by decide) hc verified
    (by decide +kernel)

end ConductorDescent.Census24.OddLabels
