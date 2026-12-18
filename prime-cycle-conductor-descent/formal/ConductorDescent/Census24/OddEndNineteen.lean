module

public import ConductorDescent.Census24.OddNineteen
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 19
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 19. -/
def sample19 : Parameters := ⟨100000231,46036904,52182529⟩

theorem good19 : sample19.Good 19 := by decide +kernel

private theorem part0 :
    accepts 19 sample19 none ((outputs plan19).take 22) = true := by decide +kernel

private theorem part22 :
    accepts 19 sample19 none (((outputs plan19).drop 22).take 22) = true := by decide +kernel

private theorem part44 :
    accepts 19 sample19 none (((outputs plan19).drop 44).take 22) = true := by decide +kernel

private theorem part66 :
    accepts 19 sample19 none (((outputs plan19).drop 66).take 22) = true := by decide +kernel

private theorem part88 :
    accepts 19 sample19 none ((outputs plan19).drop 88) = true := by decide +kernel

theorem compared19 : accepts 19 sample19 none (outputs plan19) = true := by
  refine Parity.split 22 part0 ?_
  refine Parity.split 22 part22 ?_
  rw [List.drop_drop]
  refine Parity.split 22 part44 ?_
  rw [List.drop_drop]
  refine Parity.split 22 part66 ?_
  rw [List.drop_drop]
  exact part88

end Parity

theorem pure19 (h : BaseBound) (hc : Criterion 2) : PureAt 19 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact from19 hc (Parity.closed (by decide) (by decide) h
    Parity.good19 Parity.compared19)

end ConductorDescent.Census24.OddLabels
