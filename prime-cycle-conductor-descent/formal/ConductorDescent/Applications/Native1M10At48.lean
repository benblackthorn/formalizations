module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 48 through 95

The first moment is (1, 10). Check 1,355,210 representatives
in 12 separate comparisons for a total weight of 2,311,119.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 10 48 4 195036 := by
  refine verified (eval% ((delta% proposal) 1 10 48 4)) ?_
  decide +kernel

private theorem part2 : Window 1 10 52 4 192640 := by
  refine verified (eval% ((delta% proposal) 1 10 52 4)) ?_
  decide +kernel

private theorem part3 : Window 1 10 56 4 195865 := by
  refine verified (eval% ((delta% proposal) 1 10 56 4)) ?_
  decide +kernel

private theorem part4 : Window 1 10 60 4 194110 := by
  refine verified (eval% ((delta% proposal) 1 10 60 4)) ?_
  decide +kernel

private theorem part5 : Window 1 10 64 4 194582 := by
  refine verified (eval% ((delta% proposal) 1 10 64 4)) ?_
  decide +kernel

private theorem part6 : Window 1 10 68 4 180420 := by
  refine verified (eval% ((delta% proposal) 1 10 68 4)) ?_
  decide +kernel

private theorem part7 : Window 1 10 72 4 181864 := by
  refine verified (eval% ((delta% proposal) 1 10 72 4)) ?_
  decide +kernel

private theorem part8 : Window 1 10 76 4 182006 := by
  refine verified (eval% ((delta% proposal) 1 10 76 4)) ?_
  decide +kernel

private theorem part9 : Window 1 10 80 4 181423 := by
  refine verified (eval% ((delta% proposal) 1 10 80 4)) ?_
  decide +kernel

private theorem part10 : Window 1 10 84 4 196309 := by
  refine verified (eval% ((delta% proposal) 1 10 84 4)) ?_
  decide +kernel

private theorem part11 : Window 1 10 88 4 207178 := by
  refine verified (eval% ((delta% proposal) 1 10 88 4)) ?_
  decide +kernel

private theorem part12 : Window 1 10 92 4 209686 := by
  refine verified (eval% ((delta% proposal) 1 10 92 4)) ?_
  decide +kernel

theorem interval_1_10_48 : Window 1 10 48 48 2311119 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
