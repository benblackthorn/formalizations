module

public import ConductorDescent.Census24.OddTwentyThree
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 23
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 23. -/
def sample23 : Parameters := ⟨100004461,92790455,59445108⟩

theorem good23 : sample23.Good 23 := by decide +kernel

theorem compared23 : accepts 23 sample23 none (outputs plan23) = true := by decide +kernel

end Parity

theorem pure23 (h : BaseBound) (hc : Criterion 2) : PureAt 23 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact from23 hc (Parity.closed (by decide) (by decide) h
    Parity.good23 Parity.compared23)

end ConductorDescent.Census24.OddLabels
