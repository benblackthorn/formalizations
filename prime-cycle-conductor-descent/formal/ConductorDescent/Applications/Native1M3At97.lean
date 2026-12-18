module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 97 through 144

The first moment is (1, 3). Check 1,395,379 representatives
in 12 separate comparisons for a total weight of 2,402,934.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 3 97 4 195786 := by
  refine verified (eval% ((delta% proposal) 1 3 97 4)) ?_
  decide +kernel

private theorem part2 : Window 1 3 101 4 194759 := by
  refine verified (eval% ((delta% proposal) 1 3 101 4)) ?_
  decide +kernel

private theorem part3 : Window 1 3 105 4 209850 := by
  refine verified (eval% ((delta% proposal) 1 3 105 4)) ?_
  decide +kernel

private theorem part4 : Window 1 3 109 4 208428 := by
  refine verified (eval% ((delta% proposal) 1 3 109 4)) ?_
  decide +kernel

private theorem part5 : Window 1 3 113 4 208152 := by
  refine verified (eval% ((delta% proposal) 1 3 113 4)) ?_
  decide +kernel

private theorem part6 : Window 1 3 117 4 209316 := by
  refine verified (eval% ((delta% proposal) 1 3 117 4)) ?_
  decide +kernel

private theorem part7 : Window 1 3 121 4 206404 := by
  refine verified (eval% ((delta% proposal) 1 3 121 4)) ?_
  decide +kernel

private theorem part8 : Window 1 3 125 4 194792 := by
  refine verified (eval% ((delta% proposal) 1 3 125 4)) ?_
  decide +kernel

private theorem part9 : Window 1 3 129 4 195850 := by
  refine verified (eval% ((delta% proposal) 1 3 129 4)) ?_
  decide +kernel

private theorem part10 : Window 1 3 133 4 196460 := by
  refine verified (eval% ((delta% proposal) 1 3 133 4)) ?_
  decide +kernel

private theorem part11 : Window 1 3 137 4 194593 := by
  refine verified (eval% ((delta% proposal) 1 3 137 4)) ?_
  decide +kernel

private theorem part12 : Window 1 3 141 4 188544 := by
  refine verified (eval% ((delta% proposal) 1 3 141 4)) ?_
  decide +kernel

theorem interval_1_3_97 : Window 1 3 97 48 2402934 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
