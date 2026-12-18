module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 96 through 143

The first moment is (1, 5). Check 1,431,003 representatives
in 12 separate comparisons for a total weight of 2,368,782.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 5 96 4 181325 := by
  refine verified (eval% ((delta% proposal) 1 5 96 4)) ?_
  decide +kernel

private theorem part2 : Window 1 5 100 4 183175 := by
  refine verified (eval% ((delta% proposal) 1 5 100 4)) ?_
  decide +kernel

private theorem part3 : Window 1 5 104 4 191130 := by
  refine verified (eval% ((delta% proposal) 1 5 104 4)) ?_
  decide +kernel

private theorem part4 : Window 1 5 108 4 195784 := by
  refine verified (eval% ((delta% proposal) 1 5 108 4)) ?_
  decide +kernel

private theorem part5 : Window 1 5 112 4 194573 := by
  refine verified (eval% ((delta% proposal) 1 5 112 4)) ?_
  decide +kernel

private theorem part6 : Window 1 5 116 4 197214 := by
  refine verified (eval% ((delta% proposal) 1 5 116 4)) ?_
  decide +kernel

private theorem part7 : Window 1 5 120 4 198584 := by
  refine verified (eval% ((delta% proposal) 1 5 120 4)) ?_
  decide +kernel

private theorem part8 : Window 1 5 124 4 207899 := by
  refine verified (eval% ((delta% proposal) 1 5 124 4)) ?_
  decide +kernel

private theorem part9 : Window 1 5 128 4 209025 := by
  refine verified (eval% ((delta% proposal) 1 5 128 4)) ?_
  decide +kernel

private theorem part10 : Window 1 5 132 4 206037 := by
  refine verified (eval% ((delta% proposal) 1 5 132 4)) ?_
  decide +kernel

private theorem part11 : Window 1 5 136 4 204660 := by
  refine verified (eval% ((delta% proposal) 1 5 136 4)) ?_
  decide +kernel

private theorem part12 : Window 1 5 140 4 199376 := by
  refine verified (eval% ((delta% proposal) 1 5 140 4)) ?_
  decide +kernel

theorem interval_1_5_96 : Window 1 5 96 48 2368782 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
