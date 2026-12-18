module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 48 through 95

The first moment is (1, 0). Check 1,435,438 representatives
in 12 separate comparisons for a total weight of 2,491,736.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 0 48 4 212472 := by
  refine verified (eval% ((delta% proposal) 1 0 48 4)) ?_
  decide +kernel

private theorem part2 : Window 1 0 52 4 211012 := by
  refine verified (eval% ((delta% proposal) 1 0 52 4)) ?_
  decide +kernel

private theorem part3 : Window 1 0 56 4 210300 := by
  refine verified (eval% ((delta% proposal) 1 0 56 4)) ?_
  decide +kernel

private theorem part4 : Window 1 0 60 4 209400 := by
  refine verified (eval% ((delta% proposal) 1 0 60 4)) ?_
  decide +kernel

private theorem part5 : Window 1 0 64 4 207760 := by
  refine verified (eval% ((delta% proposal) 1 0 64 4)) ?_
  decide +kernel

private theorem part6 : Window 1 0 68 4 210672 := by
  refine verified (eval% ((delta% proposal) 1 0 68 4)) ?_
  decide +kernel

private theorem part7 : Window 1 0 72 4 208972 := by
  refine verified (eval% ((delta% proposal) 1 0 72 4)) ?_
  decide +kernel

private theorem part8 : Window 1 0 76 4 212172 := by
  refine verified (eval% ((delta% proposal) 1 0 76 4)) ?_
  decide +kernel

private theorem part9 : Window 1 0 80 4 211568 := by
  refine verified (eval% ((delta% proposal) 1 0 80 4)) ?_
  decide +kernel

private theorem part10 : Window 1 0 84 4 203740 := by
  refine verified (eval% ((delta% proposal) 1 0 84 4)) ?_
  decide +kernel

private theorem part11 : Window 1 0 88 4 196846 := by
  refine verified (eval% ((delta% proposal) 1 0 88 4)) ?_
  decide +kernel

private theorem part12 : Window 1 0 92 4 196822 := by
  refine verified (eval% ((delta% proposal) 1 0 92 4)) ?_
  decide +kernel

theorem interval_1_0_48 : Window 1 0 48 48 2491736 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
