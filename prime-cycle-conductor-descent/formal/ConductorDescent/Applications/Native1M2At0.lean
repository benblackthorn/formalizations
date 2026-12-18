module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 47

The first moment is (1, 2). Check 1,395,426 representatives
in 12 separate comparisons for a total weight of 2,414,827.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 2 0 4 182236 := by
  refine verified (eval% ((delta% proposal) 1 2 0 4)) ?_
  decide +kernel

private theorem part2 : Window 1 2 4 4 209356 := by
  refine verified (eval% ((delta% proposal) 1 2 4 4)) ?_
  decide +kernel

private theorem part3 : Window 1 2 8 4 206830 := by
  refine verified (eval% ((delta% proposal) 1 2 8 4)) ?_
  decide +kernel

private theorem part4 : Window 1 2 12 4 209042 := by
  refine verified (eval% ((delta% proposal) 1 2 12 4)) ?_
  decide +kernel

private theorem part5 : Window 1 2 16 4 210902 := by
  refine verified (eval% ((delta% proposal) 1 2 16 4)) ?_
  decide +kernel

private theorem part6 : Window 1 2 20 4 207190 := by
  refine verified (eval% ((delta% proposal) 1 2 20 4)) ?_
  decide +kernel

private theorem part7 : Window 1 2 24 4 208500 := by
  refine verified (eval% ((delta% proposal) 1 2 24 4)) ?_
  decide +kernel

private theorem part8 : Window 1 2 28 4 199360 := by
  refine verified (eval% ((delta% proposal) 1 2 28 4)) ?_
  decide +kernel

private theorem part9 : Window 1 2 32 4 194847 := by
  refine verified (eval% ((delta% proposal) 1 2 32 4)) ?_
  decide +kernel

private theorem part10 : Window 1 2 36 4 195040 := by
  refine verified (eval% ((delta% proposal) 1 2 36 4)) ?_
  decide +kernel

private theorem part11 : Window 1 2 40 4 195262 := by
  refine verified (eval% ((delta% proposal) 1 2 40 4)) ?_
  decide +kernel

private theorem part12 : Window 1 2 44 4 196262 := by
  refine verified (eval% ((delta% proposal) 1 2 44 4)) ?_
  decide +kernel

theorem interval_1_2_0 : Window 1 2 0 48 2414827 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
