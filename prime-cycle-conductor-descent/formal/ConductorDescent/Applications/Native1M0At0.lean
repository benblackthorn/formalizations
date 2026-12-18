module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 47

The first moment is (1, 0). Check 1,421,948 representatives
in 12 separate comparisons for a total weight of 2,354,268.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 0 0 4 184952 := by
  refine verified (eval% ((delta% proposal) 1 0 0 4)) ?_
  decide +kernel

private theorem part2 : Window 1 0 4 4 210492 := by
  refine verified (eval% ((delta% proposal) 1 0 4 4)) ?_
  decide +kernel

private theorem part3 : Window 1 0 8 4 208322 := by
  refine verified (eval% ((delta% proposal) 1 0 8 4)) ?_
  decide +kernel

private theorem part4 : Window 1 0 12 4 207052 := by
  refine verified (eval% ((delta% proposal) 1 0 12 4)) ?_
  decide +kernel

private theorem part5 : Window 1 0 16 4 208134 := by
  refine verified (eval% ((delta% proposal) 1 0 16 4)) ?_
  decide +kernel

private theorem part6 : Window 1 0 20 4 206966 := by
  refine verified (eval% ((delta% proposal) 1 0 20 4)) ?_
  decide +kernel

private theorem part7 : Window 1 0 24 4 207432 := by
  refine verified (eval% ((delta% proposal) 1 0 24 4)) ?_
  decide +kernel

private theorem part8 : Window 1 0 28 4 189394 := by
  refine verified (eval% ((delta% proposal) 1 0 28 4)) ?_
  decide +kernel

private theorem part9 : Window 1 0 32 4 184450 := by
  refine verified (eval% ((delta% proposal) 1 0 32 4)) ?_
  decide +kernel

private theorem part10 : Window 1 0 36 4 182242 := by
  refine verified (eval% ((delta% proposal) 1 0 36 4)) ?_
  decide +kernel

private theorem part11 : Window 1 0 40 4 181930 := by
  refine verified (eval% ((delta% proposal) 1 0 40 4)) ?_
  decide +kernel

private theorem part12 : Window 1 0 44 4 182902 := by
  refine verified (eval% ((delta% proposal) 1 0 44 4)) ?_
  decide +kernel

theorem interval_1_0_0 : Window 1 0 0 48 2354268 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
