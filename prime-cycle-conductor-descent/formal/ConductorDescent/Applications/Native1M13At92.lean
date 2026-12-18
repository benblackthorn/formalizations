module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 92 through 139

The first moment is (1, 13). Check 1,395,296 representatives
in 12 separate comparisons for a total weight of 2,402,868.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 13 92 4 196403 := by
  refine verified (eval% ((delta% proposal) 1 13 92 4)) ?_
  decide +kernel

private theorem part2 : Window 1 13 96 4 195343 := by
  refine verified (eval% ((delta% proposal) 1 13 96 4)) ?_
  decide +kernel

private theorem part3 : Window 1 13 100 4 195624 := by
  refine verified (eval% ((delta% proposal) 1 13 100 4)) ?_
  decide +kernel

private theorem part4 : Window 1 13 104 4 196866 := by
  refine verified (eval% ((delta% proposal) 1 13 104 4)) ?_
  decide +kernel

private theorem part5 : Window 1 13 108 4 196498 := by
  refine verified (eval% ((delta% proposal) 1 13 108 4)) ?_
  decide +kernel

private theorem part6 : Window 1 13 112 4 197491 := by
  refine verified (eval% ((delta% proposal) 1 13 112 4)) ?_
  decide +kernel

private theorem part7 : Window 1 13 116 4 193204 := by
  refine verified (eval% ((delta% proposal) 1 13 116 4)) ?_
  decide +kernel

private theorem part8 : Window 1 13 120 4 194269 := by
  refine verified (eval% ((delta% proposal) 1 13 120 4)) ?_
  decide +kernel

private theorem part9 : Window 1 13 124 4 208464 := by
  refine verified (eval% ((delta% proposal) 1 13 124 4)) ?_
  decide +kernel

private theorem part10 : Window 1 13 128 4 208734 := by
  refine verified (eval% ((delta% proposal) 1 13 128 4)) ?_
  decide +kernel

private theorem part11 : Window 1 13 132 4 210012 := by
  refine verified (eval% ((delta% proposal) 1 13 132 4)) ?_
  decide +kernel

private theorem part12 : Window 1 13 136 4 209960 := by
  refine verified (eval% ((delta% proposal) 1 13 136 4)) ?_
  decide +kernel

theorem interval_1_13_92 : Window 1 13 92 48 2402868 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
