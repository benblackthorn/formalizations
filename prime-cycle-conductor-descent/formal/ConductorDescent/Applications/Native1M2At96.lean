module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 96 through 143

The first moment is (1, 2). Check 1,404,045 representatives
in 12 separate comparisons for a total weight of 2,369,340.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 2 96 4 206982 := by
  refine verified (eval% ((delta% proposal) 1 2 96 4)) ?_
  decide +kernel

private theorem part2 : Window 1 2 100 4 207199 := by
  refine verified (eval% ((delta% proposal) 1 2 100 4)) ?_
  decide +kernel

private theorem part3 : Window 1 2 104 4 196758 := by
  refine verified (eval% ((delta% proposal) 1 2 104 4)) ?_
  decide +kernel

private theorem part4 : Window 1 2 108 4 196065 := by
  refine verified (eval% ((delta% proposal) 1 2 108 4)) ?_
  decide +kernel

private theorem part5 : Window 1 2 112 4 196433 := by
  refine verified (eval% ((delta% proposal) 1 2 112 4)) ?_
  decide +kernel

private theorem part6 : Window 1 2 116 4 194765 := by
  refine verified (eval% ((delta% proposal) 1 2 116 4)) ?_
  decide +kernel

private theorem part7 : Window 1 2 120 4 195841 := by
  refine verified (eval% ((delta% proposal) 1 2 120 4)) ?_
  decide +kernel

private theorem part8 : Window 1 2 124 4 194815 := by
  refine verified (eval% ((delta% proposal) 1 2 124 4)) ?_
  decide +kernel

private theorem part9 : Window 1 2 128 4 195795 := by
  refine verified (eval% ((delta% proposal) 1 2 128 4)) ?_
  decide +kernel

private theorem part10 : Window 1 2 132 4 195587 := by
  refine verified (eval% ((delta% proposal) 1 2 132 4)) ?_
  decide +kernel

private theorem part11 : Window 1 2 136 4 193871 := by
  refine verified (eval% ((delta% proposal) 1 2 136 4)) ?_
  decide +kernel

private theorem part12 : Window 1 2 140 4 195229 := by
  refine verified (eval% ((delta% proposal) 1 2 140 4)) ?_
  decide +kernel

theorem interval_1_2_96 : Window 1 2 96 48 2369340 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
