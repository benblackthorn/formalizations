module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 96 through 143

The first moment is (1, 4). Check 1,382,204 representatives
in 12 separate comparisons for a total weight of 2,377,516.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 4 96 4 182025 := by
  refine verified (eval% ((delta% proposal) 1 4 96 4)) ?_
  decide +kernel

private theorem part2 : Window 1 4 100 4 180803 := by
  refine verified (eval% ((delta% proposal) 1 4 100 4)) ?_
  decide +kernel

private theorem part3 : Window 1 4 104 4 201980 := by
  refine verified (eval% ((delta% proposal) 1 4 104 4)) ?_
  decide +kernel

private theorem part4 : Window 1 4 108 4 208220 := by
  refine verified (eval% ((delta% proposal) 1 4 108 4)) ?_
  decide +kernel

private theorem part5 : Window 1 4 112 4 209388 := by
  refine verified (eval% ((delta% proposal) 1 4 112 4)) ?_
  decide +kernel

private theorem part6 : Window 1 4 116 4 207308 := by
  refine verified (eval% ((delta% proposal) 1 4 116 4)) ?_
  decide +kernel

private theorem part7 : Window 1 4 120 4 208370 := by
  refine verified (eval% ((delta% proposal) 1 4 120 4)) ?_
  decide +kernel

private theorem part8 : Window 1 4 124 4 195267 := by
  refine verified (eval% ((delta% proposal) 1 4 124 4)) ?_
  decide +kernel

private theorem part9 : Window 1 4 128 4 196143 := by
  refine verified (eval% ((delta% proposal) 1 4 128 4)) ?_
  decide +kernel

private theorem part10 : Window 1 4 132 4 193505 := by
  refine verified (eval% ((delta% proposal) 1 4 132 4)) ?_
  decide +kernel

private theorem part11 : Window 1 4 136 4 195476 := by
  refine verified (eval% ((delta% proposal) 1 4 136 4)) ?_
  decide +kernel

private theorem part12 : Window 1 4 140 4 199031 := by
  refine verified (eval% ((delta% proposal) 1 4 140 4)) ?_
  decide +kernel

theorem interval_1_4_96 : Window 1 4 96 48 2377516 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
