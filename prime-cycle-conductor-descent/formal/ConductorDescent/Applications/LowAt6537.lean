module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 6537 through 10520

Check 1,052,508 wide representatives in 8 successive
comparisons for a total weight of 64,940,076.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 6537 [6741, 8342, 8726, 9317, 9558, 9746, 9878, 10521])

private theorem part1 : Window 6537 204 7982712 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 6741 1601 8124084 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 8342 384 8301528 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 8726 591 8183052 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 9317 241 8022672 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 9558 188 8104860 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 9746 132 8132292 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

private theorem part8 : Window 9878 643 8088876 := by
  refine verified (banks.getD 7 (0, [])) ?_
  decide +kernel

theorem interval_6537 : Window 6537 3984 64940076 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
