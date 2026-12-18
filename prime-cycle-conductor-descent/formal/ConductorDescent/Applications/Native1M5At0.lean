module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 47

The first moment is (1, 5). Check 1,394,269 representatives
in 12 separate comparisons for a total weight of 2,413,524.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 5 0 4 182836 := by
  refine verified (eval% ((delta% proposal) 1 5 0 4)) ?_
  decide +kernel

private theorem part2 : Window 1 5 4 4 209604 := by
  refine verified (eval% ((delta% proposal) 1 5 4 4)) ?_
  decide +kernel

private theorem part3 : Window 1 5 8 4 200077 := by
  refine verified (eval% ((delta% proposal) 1 5 8 4)) ?_
  decide +kernel

private theorem part4 : Window 1 5 12 4 195122 := by
  refine verified (eval% ((delta% proposal) 1 5 12 4)) ?_
  decide +kernel

private theorem part5 : Window 1 5 16 4 194317 := by
  refine verified (eval% ((delta% proposal) 1 5 16 4)) ?_
  decide +kernel

private theorem part6 : Window 1 5 20 4 195379 := by
  refine verified (eval% ((delta% proposal) 1 5 20 4)) ?_
  decide +kernel

private theorem part7 : Window 1 5 24 4 198037 := by
  refine verified (eval% ((delta% proposal) 1 5 24 4)) ?_
  decide +kernel

private theorem part8 : Window 1 5 28 4 203940 := by
  refine verified (eval% ((delta% proposal) 1 5 28 4)) ?_
  decide +kernel

private theorem part9 : Window 1 5 32 4 208036 := by
  refine verified (eval% ((delta% proposal) 1 5 32 4)) ?_
  decide +kernel

private theorem part10 : Window 1 5 36 4 206718 := by
  refine verified (eval% ((delta% proposal) 1 5 36 4)) ?_
  decide +kernel

private theorem part11 : Window 1 5 40 4 209620 := by
  refine verified (eval% ((delta% proposal) 1 5 40 4)) ?_
  decide +kernel

private theorem part12 : Window 1 5 44 4 209838 := by
  refine verified (eval% ((delta% proposal) 1 5 44 4)) ?_
  decide +kernel

theorem interval_1_5_0 : Window 1 5 0 48 2413524 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
