module

public import ConductorDescent.Census24.OddLowerSeven

/-!
# The remaining parity comparisons at multiplier seven
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridSeven

private theorem part510 :
    accepts 7 sample kept (((outputs plan7).drop 510).take 34) = true := by decide +kernel

private theorem part544 :
    accepts 7 sample kept (((outputs plan7).drop 544).take 34) = true := by decide +kernel

private theorem part578 :
    accepts 7 sample kept (((outputs plan7).drop 578).take 34) = true := by decide +kernel

private theorem part612 :
    accepts 7 sample kept (((outputs plan7).drop 612).take 34) = true := by decide +kernel

private theorem part646 :
    accepts 7 sample kept (((outputs plan7).drop 646).take 34) = true := by decide +kernel

private theorem part680 :
    accepts 7 sample kept (((outputs plan7).drop 680).take 34) = true := by decide +kernel

private theorem part714 :
    accepts 7 sample kept (((outputs plan7).drop 714).take 34) = true := by decide +kernel

private theorem part748 :
    accepts 7 sample kept (((outputs plan7).drop 748).take 34) = true := by decide +kernel

private theorem part782 :
    accepts 7 sample kept (((outputs plan7).drop 782).take 34) = true := by decide +kernel

private theorem part816 :
    accepts 7 sample kept (((outputs plan7).drop 816).take 34) = true := by decide +kernel

private theorem part850 :
    accepts 7 sample kept (((outputs plan7).drop 850).take 34) = true := by decide +kernel

private theorem part884 :
    accepts 7 sample kept (((outputs plan7).drop 884).take 34) = true := by decide +kernel

private theorem part918 :
    accepts 7 sample kept (((outputs plan7).drop 918).take 34) = true := by decide +kernel

private theorem part952 :
    accepts 7 sample kept (((outputs plan7).drop 952).take 34) = true := by decide +kernel

private theorem part986 :
    accepts 7 sample kept ((outputs plan7).drop 986) = true := by decide +kernel

theorem covered : accepts 7 sample kept (outputs plan7) = true := by
  refine Parity.split 510 lower ?_
  refine Parity.split 34 part510 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part544 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part578 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part612 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part646 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part680 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part714 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part748 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part782 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part816 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part850 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part884 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part918 ?_
  rw [List.drop_drop]
  refine Parity.split 34 part952 ?_
  rw [List.drop_drop]
  exact part986

end Parity.GridSeven

end ConductorDescent.Census24.OddLabels
