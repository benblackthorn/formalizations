module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 97 through 139

The first moment is (1, 7). Check 1,325,020 representatives
in 12 separate comparisons for a total weight of 2,230,187.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 7 97 4 208902 := by
  refine verified (eval% ((delta% proposal) 1 7 97 4)) ?_
  decide +kernel

private theorem part2 : Window 1 7 101 4 207474 := by
  refine verified (eval% ((delta% proposal) 1 7 101 4)) ?_
  decide +kernel

private theorem part3 : Window 1 7 105 4 196559 := by
  refine verified (eval% ((delta% proposal) 1 7 105 4)) ?_
  decide +kernel

private theorem part4 : Window 1 7 109 4 195681 := by
  refine verified (eval% ((delta% proposal) 1 7 109 4)) ?_
  decide +kernel

private theorem part5 : Window 1 7 113 4 194364 := by
  refine verified (eval% ((delta% proposal) 1 7 113 4)) ?_
  decide +kernel

private theorem part6 : Window 1 7 117 4 196815 := by
  refine verified (eval% ((delta% proposal) 1 7 117 4)) ?_
  decide +kernel

private theorem part7 : Window 1 7 121 4 201464 := by
  refine verified (eval% ((delta% proposal) 1 7 121 4)) ?_
  decide +kernel

private theorem part8 : Window 1 7 125 3 164908 := by
  refine verified (eval% ((delta% proposal) 1 7 125 3)) ?_
  decide +kernel

private theorem part9 : Window 1 7 128 3 166230 := by
  refine verified (eval% ((delta% proposal) 1 7 128 3)) ?_
  decide +kernel

private theorem part10 : Window 1 7 131 3 165904 := by
  refine verified (eval% ((delta% proposal) 1 7 131 3)) ?_
  decide +kernel

private theorem part11 : Window 1 7 134 3 165884 := by
  refine verified (eval% ((delta% proposal) 1 7 134 3)) ?_
  decide +kernel

private theorem part12 : Window 1 7 137 3 166002 := by
  refine verified (eval% ((delta% proposal) 1 7 137 3)) ?_
  decide +kernel

theorem interval_1_7_97 : Window 1 7 97 43 2230187 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
