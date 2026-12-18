module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 48

The first moment is (1, 3). Check 1,371,804 representatives
in 12 separate comparisons for a total weight of 2,339,451.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 3 0 5 204832 := by
  refine verified (eval% ((delta% proposal) 1 3 0 5)) ?_
  decide +kernel

private theorem part2 : Window 1 3 5 4 182615 := by
  refine verified (eval% ((delta% proposal) 1 3 5 4)) ?_
  decide +kernel

private theorem part3 : Window 1 3 9 4 202915 := by
  refine verified (eval% ((delta% proposal) 1 3 9 4)) ?_
  decide +kernel

private theorem part4 : Window 1 3 13 4 206506 := by
  refine verified (eval% ((delta% proposal) 1 3 13 4)) ?_
  decide +kernel

private theorem part5 : Window 1 3 17 4 210354 := by
  refine verified (eval% ((delta% proposal) 1 3 17 4)) ?_
  decide +kernel

private theorem part6 : Window 1 3 21 4 210596 := by
  refine verified (eval% ((delta% proposal) 1 3 21 4)) ?_
  decide +kernel

private theorem part7 : Window 1 3 25 4 208840 := by
  refine verified (eval% ((delta% proposal) 1 3 25 4)) ?_
  decide +kernel

private theorem part8 : Window 1 3 29 4 182153 := by
  refine verified (eval% ((delta% proposal) 1 3 29 4)) ?_
  decide +kernel

private theorem part9 : Window 1 3 33 4 179971 := by
  refine verified (eval% ((delta% proposal) 1 3 33 4)) ?_
  decide +kernel

private theorem part10 : Window 1 3 37 4 183402 := by
  refine verified (eval% ((delta% proposal) 1 3 37 4)) ?_
  decide +kernel

private theorem part11 : Window 1 3 41 4 181560 := by
  refine verified (eval% ((delta% proposal) 1 3 41 4)) ?_
  decide +kernel

private theorem part12 : Window 1 3 45 4 185707 := by
  refine verified (eval% ((delta% proposal) 1 3 45 4)) ?_
  decide +kernel

theorem interval_1_3_0 : Window 1 3 0 49 2339451 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
