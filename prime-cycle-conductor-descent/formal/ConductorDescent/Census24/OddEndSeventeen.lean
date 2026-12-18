module

public import ConductorDescent.Census24.OddSeventeen
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 17
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 17. -/
def sample17 : Parameters := ⟨100000801,87649778,60573875⟩

theorem good17 : sample17.Good 17 := by decide +kernel

private theorem part0 :
    accepts 17 sample17 none ((outputs plan17).take 31) = true := by decide +kernel

private theorem part31 :
    accepts 17 sample17 none (((outputs plan17).drop 31).take 31) = true := by decide +kernel

private theorem part62 :
    accepts 17 sample17 none (((outputs plan17).drop 62).take 31) = true := by decide +kernel

private theorem part93 :
    accepts 17 sample17 none (((outputs plan17).drop 93).take 31) = true := by decide +kernel

private theorem part124 :
    accepts 17 sample17 none (((outputs plan17).drop 124).take 31) = true := by decide +kernel

private theorem part155 :
    accepts 17 sample17 none (((outputs plan17).drop 155).take 31) = true := by decide +kernel

private theorem part186 :
    accepts 17 sample17 none ((outputs plan17).drop 186) = true := by decide +kernel

theorem compared17 : accepts 17 sample17 none (outputs plan17) = true := by
  refine Parity.split 31 part0 ?_
  refine Parity.split 31 part31 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part62 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part93 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part124 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part155 ?_
  rw [List.drop_drop]
  exact part186

end Parity

theorem pure17 (h : BaseBound) (hc : Criterion 2) : PureAt 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact from17 hc (Parity.closed (by decide) (by decide) h
    Parity.good17 Parity.compared17)

end ConductorDescent.Census24.OddLabels
