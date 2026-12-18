module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 96 through 143

The first moment is (1, 10). Check 1,428,730 representatives
in 12 separate comparisons for a total weight of 2,366,272.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 10 96 4 209802 := by
  refine verified (eval% ((delta% proposal) 1 10 96 4)) ?_
  decide +kernel

private theorem part2 : Window 1 10 100 4 207444 := by
  refine verified (eval% ((delta% proposal) 1 10 100 4)) ?_
  decide +kernel

private theorem part3 : Window 1 10 104 4 207441 := by
  refine verified (eval% ((delta% proposal) 1 10 104 4)) ?_
  decide +kernel

private theorem part4 : Window 1 10 108 4 205549 := by
  refine verified (eval% ((delta% proposal) 1 10 108 4)) ?_
  decide +kernel

private theorem part5 : Window 1 10 112 4 208397 := by
  refine verified (eval% ((delta% proposal) 1 10 112 4)) ?_
  decide +kernel

private theorem part6 : Window 1 10 116 4 207139 := by
  refine verified (eval% ((delta% proposal) 1 10 116 4)) ?_
  decide +kernel

private theorem part7 : Window 1 10 120 4 207733 := by
  refine verified (eval% ((delta% proposal) 1 10 120 4)) ?_
  decide +kernel

private theorem part8 : Window 1 10 124 4 183870 := by
  refine verified (eval% ((delta% proposal) 1 10 124 4)) ?_
  decide +kernel

private theorem part9 : Window 1 10 128 4 182617 := by
  refine verified (eval% ((delta% proposal) 1 10 128 4)) ?_
  decide +kernel

private theorem part10 : Window 1 10 132 4 181109 := by
  refine verified (eval% ((delta% proposal) 1 10 132 4)) ?_
  decide +kernel

private theorem part11 : Window 1 10 136 4 180299 := by
  refine verified (eval% ((delta% proposal) 1 10 136 4)) ?_
  decide +kernel

private theorem part12 : Window 1 10 140 4 184872 := by
  refine verified (eval% ((delta% proposal) 1 10 140 4)) ?_
  decide +kernel

theorem interval_1_10_96 : Window 1 10 96 48 2366272 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
