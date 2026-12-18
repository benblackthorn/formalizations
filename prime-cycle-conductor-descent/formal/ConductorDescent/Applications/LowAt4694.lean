module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 4694 through 6536

Check 913,875 wide representatives in 7 successive
comparisons for a total weight of 56,899,908.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 4694 [5218, 5445, 5525, 5714, 5798, 6421, 6537])

private theorem part1 : Window 4694 524 8231868 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 5218 227 7864020 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 5445 80 8233812 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 5525 189 8118252 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 5714 84 8194716 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 5798 623 8089956 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 6421 116 8167284 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

theorem interval_4694 : Window 4694 1843 56899908 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join part7)
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
