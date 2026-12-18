module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 42406 through 88409

Check 870,648 wide representatives in 7 successive
comparisons for a total weight of 50,092,884.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 42406 [42649, 43413, 43625, 87382, 87450, 87654, 88410])

private theorem part1 : Window 42406 243 7866828 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 42649 764 7779132 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 43413 212 7432560 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 43625 43757 5015088 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 87382 68 8010036 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 87450 204 6785964 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 87654 756 7203276 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

theorem interval_42406 : Window 42406 46004 50092884 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join part7)
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
