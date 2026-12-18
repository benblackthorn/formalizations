module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 48

The first moment is (1, 11). Check 1,398,099 representatives
in 12 separate comparisons for a total weight of 2,402,143.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 11 0 5 206599 := by
  refine verified (eval% ((delta% proposal) 1 11 0 5)) ?_
  decide +kernel

private theorem part2 : Window 1 11 5 4 181733 := by
  refine verified (eval% ((delta% proposal) 1 11 5 4)) ?_
  decide +kernel

private theorem part3 : Window 1 11 9 4 201068 := by
  refine verified (eval% ((delta% proposal) 1 11 9 4)) ?_
  decide +kernel

private theorem part4 : Window 1 11 13 4 206390 := by
  refine verified (eval% ((delta% proposal) 1 11 13 4)) ?_
  decide +kernel

private theorem part5 : Window 1 11 17 4 209434 := by
  refine verified (eval% ((delta% proposal) 1 11 17 4)) ?_
  decide +kernel

private theorem part6 : Window 1 11 21 4 208996 := by
  refine verified (eval% ((delta% proposal) 1 11 21 4)) ?_
  decide +kernel

private theorem part7 : Window 1 11 25 4 209760 := by
  refine verified (eval% ((delta% proposal) 1 11 25 4)) ?_
  decide +kernel

private theorem part8 : Window 1 11 29 4 195973 := by
  refine verified (eval% ((delta% proposal) 1 11 29 4)) ?_
  decide +kernel

private theorem part9 : Window 1 11 33 4 194833 := by
  refine verified (eval% ((delta% proposal) 1 11 33 4)) ?_
  decide +kernel

private theorem part10 : Window 1 11 37 4 193791 := by
  refine verified (eval% ((delta% proposal) 1 11 37 4)) ?_
  decide +kernel

private theorem part11 : Window 1 11 41 4 194975 := by
  refine verified (eval% ((delta% proposal) 1 11 41 4)) ?_
  decide +kernel

private theorem part12 : Window 1 11 45 4 198591 := by
  refine verified (eval% ((delta% proposal) 1 11 45 4)) ?_
  decide +kernel

theorem interval_1_11_0 : Window 1 11 0 49 2402143 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
