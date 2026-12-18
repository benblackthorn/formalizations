module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 38058 through 42405

Check 1,019,379 wide representatives in 8 successive
comparisons for a total weight of 61,496,604.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 38058 [38282, 38485, 38554, 39258, 39338, 39577, 42326, 42406])

private theorem part1 : Window 38058 224 8034876 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 38282 203 7236324 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 38485 69 7838100 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 38554 704 7998372 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 39258 80 7510644 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 39338 239 7693380 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 39577 2749 7607844 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

private theorem part8 : Window 42326 80 7577064 := by
  refine verified (banks.getD 7 (0, [])) ?_
  decide +kernel

theorem interval_38058 : Window 38058 4348 61496604 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
