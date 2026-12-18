module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 43

The first moment is (1, 13). Check 1,351,753 representatives
in 12 separate comparisons for a total weight of 2,265,842.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 13 0 5 205305 := by
  refine verified (eval% ((delta% proposal) 1 13 0 5)) ?_
  decide +kernel

private theorem part2 : Window 1 13 5 4 181814 := by
  refine verified (eval% ((delta% proposal) 1 13 5 4)) ?_
  decide +kernel

private theorem part3 : Window 1 13 9 4 211727 := by
  refine verified (eval% ((delta% proposal) 1 13 9 4)) ?_
  decide +kernel

private theorem part4 : Window 1 13 13 3 165682 := by
  refine verified (eval% ((delta% proposal) 1 13 13 3)) ?_
  decide +kernel

private theorem part5 : Window 1 13 16 3 164430 := by
  refine verified (eval% ((delta% proposal) 1 13 16 3)) ?_
  decide +kernel

private theorem part6 : Window 1 13 19 3 166426 := by
  refine verified (eval% ((delta% proposal) 1 13 19 3)) ?_
  decide +kernel

private theorem part7 : Window 1 13 22 3 163778 := by
  refine verified (eval% ((delta% proposal) 1 13 22 3)) ?_
  decide +kernel

private theorem part8 : Window 1 13 25 3 165926 := by
  refine verified (eval% ((delta% proposal) 1 13 25 3)) ?_
  decide +kernel

private theorem part9 : Window 1 13 28 4 210512 := by
  refine verified (eval% ((delta% proposal) 1 13 28 4)) ?_
  decide +kernel

private theorem part10 : Window 1 13 32 4 209204 := by
  refine verified (eval% ((delta% proposal) 1 13 32 4)) ?_
  decide +kernel

private theorem part11 : Window 1 13 36 4 211776 := by
  refine verified (eval% ((delta% proposal) 1 13 36 4)) ?_
  decide +kernel

private theorem part12 : Window 1 13 40 4 209262 := by
  refine verified (eval% ((delta% proposal) 1 13 40 4)) ?_
  decide +kernel

theorem interval_1_13_0 : Window 1 13 0 44 2265842 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
