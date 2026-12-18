module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 48

The first moment is (1, 7). Check 1,342,389 representatives
in 12 separate comparisons for a total weight of 2,272,691.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 7 0 5 204589 := by
  refine verified (eval% ((delta% proposal) 1 7 0 5)) ?_
  decide +kernel

private theorem part2 : Window 1 7 5 4 183603 := by
  refine verified (eval% ((delta% proposal) 1 7 5 4)) ?_
  decide +kernel

private theorem part3 : Window 1 7 9 4 190695 := by
  refine verified (eval% ((delta% proposal) 1 7 9 4)) ?_
  decide +kernel

private theorem part4 : Window 1 7 13 4 195764 := by
  refine verified (eval% ((delta% proposal) 1 7 13 4)) ?_
  decide +kernel

private theorem part5 : Window 1 7 17 4 196608 := by
  refine verified (eval% ((delta% proposal) 1 7 17 4)) ?_
  decide +kernel

private theorem part6 : Window 1 7 21 4 194507 := by
  refine verified (eval% ((delta% proposal) 1 7 21 4)) ?_
  decide +kernel

private theorem part7 : Window 1 7 25 4 194387 := by
  refine verified (eval% ((delta% proposal) 1 7 25 4)) ?_
  decide +kernel

private theorem part8 : Window 1 7 29 4 180426 := by
  refine verified (eval% ((delta% proposal) 1 7 29 4)) ?_
  decide +kernel

private theorem part9 : Window 1 7 33 4 182030 := by
  refine verified (eval% ((delta% proposal) 1 7 33 4)) ?_
  decide +kernel

private theorem part10 : Window 1 7 37 4 182402 := by
  refine verified (eval% ((delta% proposal) 1 7 37 4)) ?_
  decide +kernel

private theorem part11 : Window 1 7 41 4 180860 := by
  refine verified (eval% ((delta% proposal) 1 7 41 4)) ?_
  decide +kernel

private theorem part12 : Window 1 7 45 4 186820 := by
  refine verified (eval% ((delta% proposal) 1 7 45 4)) ?_
  decide +kernel

theorem interval_1_7_0 : Window 1 7 0 49 2272691 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
