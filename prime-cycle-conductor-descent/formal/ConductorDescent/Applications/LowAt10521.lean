module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 10521 through 18728

Check 915,003 wide representatives in 7 successive
comparisons for a total weight of 56,616,840.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 10521 [10649, 10889, 17561, 17765, 17957, 18074, 18729])

private theorem part1 : Window 10521 128 7990488 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 10649 240 8013816 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 10889 6672 8122572 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 17561 204 8049348 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 17765 192 8237052 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 17957 117 8042652 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 18074 655 8160912 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

theorem interval_10521 : Window 10521 8208 56616840 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join part7)
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
