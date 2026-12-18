module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 26729 through 38057

Check 903,387 wide representatives in 7 successive
comparisons for a total weight of 54,440,424.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 26729 [26966, 27034, 27234, 27306, 35238, 37462, 38058])

private theorem part1 : Window 26729 237 7342056 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 26966 68 7755480 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 27034 200 7750512 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 27234 72 7940484 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 27306 7932 7881300 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 35238 2224 7750512 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 37462 596 8020080 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

theorem interval_26729 : Window 26729 11329 54440424 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join part7)
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
