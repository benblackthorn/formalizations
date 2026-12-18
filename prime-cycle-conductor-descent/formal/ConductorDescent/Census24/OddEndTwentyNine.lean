module

public import ConductorDescent.Census24.OddTwentyNine
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 29
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 29. -/
def sample29 : Parameters := ⟨100003021,20316689,23714403⟩

theorem good29 : sample29.Good 29 := by decide +kernel

theorem compared29 : accepts 29 sample29 none (outputs plan29) = true := by decide +kernel

end Parity

theorem pure29 (h : BaseBound) (hc : Criterion 2) : PureAt 29 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact from29 hc (Parity.closed (by decide) (by decide) h
    Parity.good29 Parity.compared29)

end ConductorDescent.Census24.OddLabels
