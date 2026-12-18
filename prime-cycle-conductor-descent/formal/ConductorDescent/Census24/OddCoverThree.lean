module

public import ConductorDescent.Census24.OddParentsThree

/-!
# Covering the parity comparisons at multiplier 3
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

private theorem part0 :
    accepts 3 sample kept ((outputs plan3).take 5) = true := by decide +kernel

private theorem part5 :
    accepts 3 sample kept (((outputs plan3).drop 5).take 5) = true := by decide +kernel

private theorem part10 :
    accepts 3 sample kept (((outputs plan3).drop 10).take 5) = true := by decide +kernel

private theorem part15 :
    accepts 3 sample kept (((outputs plan3).drop 15).take 5) = true := by decide +kernel

private theorem part20 :
    accepts 3 sample kept (((outputs plan3).drop 20).take 5) = true := by decide +kernel

private theorem part25 :
    accepts 3 sample kept ((outputs plan3).drop 25) = true := by decide +kernel

theorem covered : accepts 3 sample kept (outputs plan3) = true := by
  refine Parity.split 5 part0 ?_
  refine Parity.split 5 part5 ?_
  rw [List.drop_drop]
  refine Parity.split 5 part10 ?_
  rw [List.drop_drop]
  refine Parity.split 5 part15 ?_
  rw [List.drop_drop]
  refine Parity.split 5 part20 ?_
  rw [List.drop_drop]
  exact part25

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
