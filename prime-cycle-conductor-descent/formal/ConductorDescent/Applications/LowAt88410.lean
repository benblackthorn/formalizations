module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 88410 through 262143

Check 822,345 wide representatives in 7 successive
comparisons for a total weight of 41,769,792.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 88410 [88490, 88746, 91754, 92586, 104858, 137313, 262144])

private theorem part1 : Window 88410 80 7560648 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 88490 256 7391952 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 88746 3008 6762012 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 91754 832 7032744 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 92586 12272 5664012 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 104858 32455 6887088 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 137313 124831 471336 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

theorem interval_88410 : Window 88410 173734 41769792 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join part7)
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
