module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 43

The first moment is (1, 1). Check 1,304,952 representatives
in 12 separate comparisons for a total weight of 2,184,114.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 1 0 5 204405 := by
  refine verified (eval% ((delta% proposal) 1 1 0 5)) ?_
  decide +kernel

private theorem part2 : Window 1 1 5 4 180509 := by
  refine verified (eval% ((delta% proposal) 1 1 5 4)) ?_
  decide +kernel

private theorem part3 : Window 1 1 9 4 191287 := by
  refine verified (eval% ((delta% proposal) 1 1 9 4)) ?_
  decide +kernel

private theorem part4 : Window 1 1 13 4 194479 := by
  refine verified (eval% ((delta% proposal) 1 1 13 4)) ?_
  decide +kernel

private theorem part5 : Window 1 1 17 4 195443 := by
  refine verified (eval% ((delta% proposal) 1 1 17 4)) ?_
  decide +kernel

private theorem part6 : Window 1 1 21 4 193563 := by
  refine verified (eval% ((delta% proposal) 1 1 21 4)) ?_
  decide +kernel

private theorem part7 : Window 1 1 25 4 195838 := by
  refine verified (eval% ((delta% proposal) 1 1 25 4)) ?_
  decide +kernel

private theorem part8 : Window 1 1 29 3 164756 := by
  refine verified (eval% ((delta% proposal) 1 1 29 3)) ?_
  decide +kernel

private theorem part9 : Window 1 1 32 3 165766 := by
  refine verified (eval% ((delta% proposal) 1 1 32 3)) ?_
  decide +kernel

private theorem part10 : Window 1 1 35 3 165738 := by
  refine verified (eval% ((delta% proposal) 1 1 35 3)) ?_
  decide +kernel

private theorem part11 : Window 1 1 38 3 166902 := by
  refine verified (eval% ((delta% proposal) 1 1 38 3)) ?_
  decide +kernel

private theorem part12 : Window 1 1 41 3 165428 := by
  refine verified (eval% ((delta% proposal) 1 1 41 3)) ?_
  decide +kernel

theorem interval_1_1_0 : Window 1 1 0 44 2184114 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
