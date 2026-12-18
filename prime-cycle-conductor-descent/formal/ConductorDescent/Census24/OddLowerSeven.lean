module

public import ConductorDescent.Census24.OddParentsSeven

/-!
# The first half of the parity comparisons at multiplier seven

The number of matching blocks is uneven. Test short lists for
the inventories with the most pairs of meetings.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridSeven

private noncomputable def initial := (outputs plan7).take 510

private theorem part0 :
    accepts 7 sample kept (initial.take 30) = true := by decide +kernel

private theorem part30 :
    accepts 7 sample kept ((initial.drop 30).take 15) = true := by decide +kernel

private theorem part45 :
    accepts 7 sample kept ((initial.drop 45).take 4) = true := by decide +kernel

private theorem part49 :
    accepts 7 sample kept ((initial.drop 49).take 2) = true := by decide +kernel

private theorem part51 :
    accepts 7 sample kept ((initial.drop 51).take 1) = true := by decide +kernel

private theorem part52 :
    accepts 7 sample kept ((initial.drop 52).take 1) = true := by decide +kernel

private theorem part53 :
    accepts 7 sample kept ((initial.drop 53).take 6) = true := by decide +kernel

private theorem part59 :
    accepts 7 sample kept ((initial.drop 59).take 4) = true := by decide +kernel

private theorem part63 :
    accepts 7 sample kept ((initial.drop 63).take 1) = true := by decide +kernel

private theorem part64 :
    accepts 7 sample kept ((initial.drop 64).take 1) = true := by decide +kernel

private theorem part65 :
    accepts 7 sample kept ((initial.drop 65).take 5) = true := by decide +kernel

private theorem part70 :
    accepts 7 sample kept ((initial.drop 70).take 21) = true := by decide +kernel

private theorem part91 :
    accepts 7 sample kept ((initial.drop 91).take 12) = true := by decide +kernel

private theorem part103 :
    accepts 7 sample kept ((initial.drop 103).take 12) = true := by decide +kernel

private theorem part115 :
    accepts 7 sample kept ((initial.drop 115).take 7) = true := by decide +kernel

private theorem part122 :
    accepts 7 sample kept ((initial.drop 122).take 8) = true := by decide +kernel

private theorem part130 :
    accepts 7 sample kept ((initial.drop 130).take 6) = true := by decide +kernel

private theorem part136 :
    accepts 7 sample kept ((initial.drop 136).take 3) = true := by decide +kernel

private theorem part139 :
    accepts 7 sample kept ((initial.drop 139).take 1) = true := by decide +kernel

private theorem part140 :
    accepts 7 sample kept ((initial.drop 140).take 18) = true := by decide +kernel

private theorem part158 :
    accepts 7 sample kept ((initial.drop 158).take 40) = true := by decide +kernel

private theorem part198 :
    accepts 7 sample kept ((initial.drop 198).take 40) = true := by decide +kernel

private theorem part238 :
    accepts 7 sample kept ((initial.drop 238).take 40) = true := by decide +kernel

private theorem part278 :
    accepts 7 sample kept ((initial.drop 278).take 39) = true := by decide +kernel

private theorem part317 :
    accepts 7 sample kept ((initial.drop 317).take 40) = true := by decide +kernel

private theorem part357 :
    accepts 7 sample kept ((initial.drop 357).take 40) = true := by decide +kernel

private theorem part397 :
    accepts 7 sample kept ((initial.drop 397).take 40) = true := by decide +kernel

private theorem part437 :
    accepts 7 sample kept ((initial.drop 437).take 40) = true := by decide +kernel

private theorem part477 :
    accepts 7 sample kept (initial.drop 477) = true := by decide +kernel

theorem lower : accepts 7 sample kept ((outputs plan7).take 510) = true := by
  change accepts 7 sample kept initial = true
  refine Parity.split 30 part0 ?_
  refine Parity.split 15 part30 ?_
  rw [List.drop_drop]
  refine Parity.split 4 part45 ?_
  rw [List.drop_drop]
  refine Parity.split 2 part49 ?_
  rw [List.drop_drop]
  refine Parity.split 1 part51 ?_
  rw [List.drop_drop]
  refine Parity.split 1 part52 ?_
  rw [List.drop_drop]
  refine Parity.split 6 part53 ?_
  rw [List.drop_drop]
  refine Parity.split 4 part59 ?_
  rw [List.drop_drop]
  refine Parity.split 1 part63 ?_
  rw [List.drop_drop]
  refine Parity.split 1 part64 ?_
  rw [List.drop_drop]
  refine Parity.split 5 part65 ?_
  rw [List.drop_drop]
  refine Parity.split 21 part70 ?_
  rw [List.drop_drop]
  refine Parity.split 12 part91 ?_
  rw [List.drop_drop]
  refine Parity.split 12 part103 ?_
  rw [List.drop_drop]
  refine Parity.split 7 part115 ?_
  rw [List.drop_drop]
  refine Parity.split 8 part122 ?_
  rw [List.drop_drop]
  refine Parity.split 6 part130 ?_
  rw [List.drop_drop]
  refine Parity.split 3 part136 ?_
  rw [List.drop_drop]
  refine Parity.split 1 part139 ?_
  rw [List.drop_drop]
  refine Parity.split 18 part140 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part158 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part198 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part238 ?_
  rw [List.drop_drop]
  refine Parity.split 39 part278 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part317 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part357 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part397 ?_
  rw [List.drop_drop]
  refine Parity.split 40 part437 ?_
  rw [List.drop_drop]
  exact part477

end Parity.GridSeven

end ConductorDescent.Census24.OddLabels
