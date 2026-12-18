module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 23122 through 26728

Check 1,011,885 wide representatives in 8 successive
comparisons for a total weight of 61,499,448.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 23122 [23189, 24997, 25242, 25894, 25961, 26026, 26214, 26729])

private theorem part1 : Window 23122 67 7516692 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 23189 1808 7655616 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 24997 245 8009496 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 25242 652 7854084 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 25894 67 7547796 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 25961 65 7612920 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 26026 188 7441956 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

private theorem part8 : Window 26214 515 7860888 := by
  refine verified (banks.getD 7 (0, [])) ?_
  decide +kernel

theorem interval_23122 : Window 23122 3607 61499448 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
