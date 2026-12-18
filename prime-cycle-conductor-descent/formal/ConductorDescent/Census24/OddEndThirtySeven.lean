module

public import ConductorDescent.Census24.OddThirtySeven
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 37
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 37. -/
def sample37 : Parameters := ⟨100003601,84184458,39157621⟩

theorem good37 : sample37.Good 37 := by decide +kernel

theorem compared37 : accepts 37 sample37 none (outputs plan37) = true := by decide +kernel

end Parity

theorem pure37 (h : BaseBound) (hc : Criterion 2) : PureAt 37 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact from37 hc (Parity.closed (by decide) (by decide) h
    Parity.good37 Parity.compared37)

end ConductorDescent.Census24.OddLabels
