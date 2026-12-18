module

public import ConductorDescent.Applications.LowProposal

/-!
# Zero-bin signatures 18729 through 21893

Check 1,023,300 wide representatives in 8 successive
comparisons for a total weight of 62,975,016.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

private noncomputable def banks : List (ℕ × List (List ℕ)) :=
  eval% ((delta% proposal) 18729 [18853, 19090, 20841, 21066, 21589, 21670, 21845, 21894])

private theorem part1 : Window 18729 124 7992972 := by
  refine verified (banks.getD 0 (0, [])) ?_
  decide +kernel

private theorem part2 : Window 18853 237 7990272 := by
  refine verified (banks.getD 1 (0, [])) ?_
  decide +kernel

private theorem part3 : Window 19090 1751 7420356 := by
  refine verified (banks.getD 2 (0, [])) ?_
  decide +kernel

private theorem part4 : Window 20841 225 8084448 := by
  refine verified (banks.getD 3 (0, [])) ?_
  decide +kernel

private theorem part5 : Window 21066 523 8078832 := by
  refine verified (banks.getD 4 (0, [])) ?_
  decide +kernel

private theorem part6 : Window 21589 81 7864452 := by
  refine verified (banks.getD 5 (0, [])) ?_
  decide +kernel

private theorem part7 : Window 21670 175 7445628 := by
  refine verified (banks.getD 6 (0, [])) ?_
  decide +kernel

private theorem part8 : Window 21845 49 8098056 := by
  refine verified (banks.getD 7 (0, [])) ?_
  decide +kernel

theorem interval_18729 : Window 18729 3165 62975016 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  exact h1.join h2

end ConductorDescent.Nineteen.Low.Check
