module

public import ConductorDescent.Census24.OddEleven
public import ConductorDescent.Census24.OddDecision

/-!
# Closure at multiplier 11
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- One choice of the two character values at multiplier 11. -/
def sample11 : Parameters := ⟨100000231,46036904,11962780⟩

theorem good11 : sample11.Good 11 := by decide +kernel

private theorem part0 :
    accepts 11 sample11 none ((outputs plan11).take 31) = true := by decide +kernel

private theorem part31 :
    accepts 11 sample11 none (((outputs plan11).drop 31).take 31) = true := by decide +kernel

private theorem part62 :
    accepts 11 sample11 none (((outputs plan11).drop 62).take 31) = true := by decide +kernel

private theorem part93 :
    accepts 11 sample11 none (((outputs plan11).drop 93).take 31) = true := by decide +kernel

private theorem part124 :
    accepts 11 sample11 none (((outputs plan11).drop 124).take 31) = true := by decide +kernel

private theorem part155 :
    accepts 11 sample11 none (((outputs plan11).drop 155).take 31) = true := by decide +kernel

private theorem part186 :
    accepts 11 sample11 none (((outputs plan11).drop 186).take 31) = true := by decide +kernel

private theorem part217 :
    accepts 11 sample11 none (((outputs plan11).drop 217).take 31) = true := by decide +kernel

private theorem part248 :
    accepts 11 sample11 none (((outputs plan11).drop 248).take 31) = true := by decide +kernel

private theorem part279 :
    accepts 11 sample11 none (((outputs plan11).drop 279).take 31) = true := by decide +kernel

private theorem part310 :
    accepts 11 sample11 none (((outputs plan11).drop 310).take 31) = true := by decide +kernel

private theorem part341 :
    accepts 11 sample11 none (((outputs plan11).drop 341).take 31) = true := by decide +kernel

private theorem part372 :
    accepts 11 sample11 none (((outputs plan11).drop 372).take 31) = true := by decide +kernel

private theorem part403 :
    accepts 11 sample11 none (((outputs plan11).drop 403).take 31) = true := by decide +kernel

private theorem part434 :
    accepts 11 sample11 none (((outputs plan11).drop 434).take 31) = true := by decide +kernel

private theorem part465 :
    accepts 11 sample11 none (((outputs plan11).drop 465).take 31) = true := by decide +kernel

private theorem part496 :
    accepts 11 sample11 none (((outputs plan11).drop 496).take 31) = true := by decide +kernel

private theorem part527 :
    accepts 11 sample11 none (((outputs plan11).drop 527).take 31) = true := by decide +kernel

private theorem part558 :
    accepts 11 sample11 none (((outputs plan11).drop 558).take 31) = true := by decide +kernel

private theorem part589 :
    accepts 11 sample11 none (((outputs plan11).drop 589).take 31) = true := by decide +kernel

private theorem part620 :
    accepts 11 sample11 none (((outputs plan11).drop 620).take 31) = true := by decide +kernel

private theorem part651 :
    accepts 11 sample11 none ((outputs plan11).drop 651) = true := by decide +kernel

theorem compared11 : accepts 11 sample11 none (outputs plan11) = true := by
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
  refine Parity.split 31 part558 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part589 ?_
  rw [List.drop_drop]
  refine Parity.split 31 part620 ?_
  rw [List.drop_drop]
  exact part651

end Parity

theorem pure11 (h : BaseBound) (hc : Criterion 2) : PureAt 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact from11 hc (Parity.closed (by decide) (by decide) h
    Parity.good11 Parity.compared11)

end ConductorDescent.Census24.OddLabels
