module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 44 through 91

The first moment is (1, 13). Check 1,317,101 representatives
in 12 separate comparisons for a total weight of 2,224,233.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 13 44 4 207792 := by
  refine verified (eval% ((delta% proposal) 1 13 44 4)) ?_
  decide +kernel

private theorem part2 : Window 1 13 48 4 181303 := by
  refine verified (eval% ((delta% proposal) 1 13 48 4)) ?_
  decide +kernel

private theorem part3 : Window 1 13 52 4 181909 := by
  refine verified (eval% ((delta% proposal) 1 13 52 4)) ?_
  decide +kernel

private theorem part4 : Window 1 13 56 4 180795 := by
  refine verified (eval% ((delta% proposal) 1 13 56 4)) ?_
  decide +kernel

private theorem part5 : Window 1 13 60 4 182253 := by
  refine verified (eval% ((delta% proposal) 1 13 60 4)) ?_
  decide +kernel

private theorem part6 : Window 1 13 64 4 180034 := by
  refine verified (eval% ((delta% proposal) 1 13 64 4)) ?_
  decide +kernel

private theorem part7 : Window 1 13 68 4 182049 := by
  refine verified (eval% ((delta% proposal) 1 13 68 4)) ?_
  decide +kernel

private theorem part8 : Window 1 13 72 4 185090 := by
  refine verified (eval% ((delta% proposal) 1 13 72 4)) ?_
  decide +kernel

private theorem part9 : Window 1 13 76 4 182688 := by
  refine verified (eval% ((delta% proposal) 1 13 76 4)) ?_
  decide +kernel

private theorem part10 : Window 1 13 80 4 180536 := by
  refine verified (eval% ((delta% proposal) 1 13 80 4)) ?_
  decide +kernel

private theorem part11 : Window 1 13 84 4 187188 := by
  refine verified (eval% ((delta% proposal) 1 13 84 4)) ?_
  decide +kernel

private theorem part12 : Window 1 13 88 4 192596 := by
  refine verified (eval% ((delta% proposal) 1 13 88 4)) ?_
  decide +kernel

theorem interval_1_13_44 : Window 1 13 44 48 2224233 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
