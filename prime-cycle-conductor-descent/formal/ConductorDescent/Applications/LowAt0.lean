module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 0 through 4693

Check 1,051,293 wide representatives in 8 successive
comparisons for a total weight of 65,963,196.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 0 [549, 1285, 1446, 2069, 2410, 2713, 4438, 4694])

private theorem part1 : Window 0 549 8363232 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 549 736 8349696 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 1285 161 8256816 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 1446 623 8256168 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 2069 341 8273016 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 2410 303 8082612 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 2713 1725 8323128 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

private theorem part8 : Window 4438 256 8058528 := by
  refine verified (banks.getD 7 (0, [])) ?_
  decide +kernel

theorem interval_0 : Window 0 4694 65963196 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
