module

public import ConductorDescent.Census24.OddThirteen
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 13
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 13. -/
def sample13 : Parameters := ⟨100000421,21868052,4115334⟩

theorem good13 : sample13.Good 13 := by decide +kernel

private theorem part0 :
    accepts 13 sample13 none ((outputs plan13).take 31) = true := by decide +kernel

private theorem part31 :
    accepts 13 sample13 none (((outputs plan13).drop 31).take 31) = true := by decide +kernel

private theorem part62 :
    accepts 13 sample13 none (((outputs plan13).drop 62).take 31) = true := by decide +kernel

private theorem part93 :
    accepts 13 sample13 none (((outputs plan13).drop 93).take 31) = true := by decide +kernel

private theorem part124 :
    accepts 13 sample13 none (((outputs plan13).drop 124).take 31) = true := by decide +kernel

private theorem part155 :
    accepts 13 sample13 none (((outputs plan13).drop 155).take 31) = true := by decide +kernel

private theorem part186 :
    accepts 13 sample13 none (((outputs plan13).drop 186).take 31) = true := by decide +kernel

private theorem part217 :
    accepts 13 sample13 none (((outputs plan13).drop 217).take 31) = true := by decide +kernel

private theorem part248 :
    accepts 13 sample13 none (((outputs plan13).drop 248).take 31) = true := by decide +kernel

private theorem part279 :
    accepts 13 sample13 none (((outputs plan13).drop 279).take 31) = true := by decide +kernel

private theorem part310 :
    accepts 13 sample13 none (((outputs plan13).drop 310).take 31) = true := by decide +kernel

private theorem part341 :
    accepts 13 sample13 none (((outputs plan13).drop 341).take 31) = true := by decide +kernel

private theorem part372 :
    accepts 13 sample13 none (((outputs plan13).drop 372).take 31) = true := by decide +kernel

private theorem part403 :
    accepts 13 sample13 none (((outputs plan13).drop 403).take 31) = true := by decide +kernel

private theorem part434 :
    accepts 13 sample13 none (((outputs plan13).drop 434).take 31) = true := by decide +kernel

private theorem part465 :
    accepts 13 sample13 none (((outputs plan13).drop 465).take 31) = true := by decide +kernel

private theorem part496 :
    accepts 13 sample13 none (((outputs plan13).drop 496).take 31) = true := by decide +kernel

private theorem part527 :
    accepts 13 sample13 none (((outputs plan13).drop 527).take 31) = true := by decide +kernel

private theorem part558 :
    accepts 13 sample13 none ((outputs plan13).drop 558) = true := by decide +kernel

theorem compared13 : accepts 13 sample13 none (outputs plan13) = true := by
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
  refine Parity.split 31 part186 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part217 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part248 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part279 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part310 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part341 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part372 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part403 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part434 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part465 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part496 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part527 ?_
  rw [List.drop_drop]
  exact part558

end Parity

theorem pure13 (h : BaseBound) (hc : Criterion 2) : PureAt 13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact from13 hc (Parity.closed (by decide) (by decide) h
    Parity.good13 Parity.compared13)

end ConductorDescent.Census24.OddLabels
