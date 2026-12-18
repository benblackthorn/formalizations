module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 21894 through 23121

Check 906,012 wide representatives in 7 successive
comparisons for a total weight of 55,521,396.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 21894 [21930, 22106, 22170, 22682, 22873, 22937, 23122])

private theorem part1 : Window 21894 36 7849224 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 21930 176 8007444 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 22106 64 7918884 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 22170 512 8115660 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 22682 191 7870176 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 22873 64 8059608 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 22937 185 7700400 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

theorem interval_21894 : Window 21894 1228 55521396 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join part7)
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
