module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 48 through 95

The first moment is (1, 2). Check 1,406,838 representatives
in 12 separate comparisons for a total weight of 2,372,526.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 2 48 4 181020 := by
  refine verified (eval% ((delta% proposal) 1 2 48 4)) ?_
  decide +kernel

private theorem part2 : Window 1 2 52 4 181801 := by
  refine verified (eval% ((delta% proposal) 1 2 52 4)) ?_
  decide +kernel

private theorem part3 : Window 1 2 56 4 182000 := by
  refine verified (eval% ((delta% proposal) 1 2 56 4)) ?_
  decide +kernel

private theorem part4 : Window 1 2 60 4 181693 := by
  refine verified (eval% ((delta% proposal) 1 2 60 4)) ?_
  decide +kernel

private theorem part5 : Window 1 2 64 4 188548 := by
  refine verified (eval% ((delta% proposal) 1 2 64 4)) ?_
  decide +kernel

private theorem part6 : Window 1 2 68 4 206120 := by
  refine verified (eval% ((delta% proposal) 1 2 68 4)) ?_
  decide +kernel

private theorem part7 : Window 1 2 72 4 207832 := by
  refine verified (eval% ((delta% proposal) 1 2 72 4)) ?_
  decide +kernel

private theorem part8 : Window 1 2 76 4 208288 := by
  refine verified (eval% ((delta% proposal) 1 2 76 4)) ?_
  decide +kernel

private theorem part9 : Window 1 2 80 4 211630 := by
  refine verified (eval% ((delta% proposal) 1 2 80 4)) ?_
  decide +kernel

private theorem part10 : Window 1 2 84 4 210042 := by
  refine verified (eval% ((delta% proposal) 1 2 84 4)) ?_
  decide +kernel

private theorem part11 : Window 1 2 88 4 205829 := by
  refine verified (eval% ((delta% proposal) 1 2 88 4)) ?_
  decide +kernel

private theorem part12 : Window 1 2 92 4 207723 := by
  refine verified (eval% ((delta% proposal) 1 2 92 4)) ?_
  decide +kernel

theorem interval_1_2_48 : Window 1 2 48 48 2372526 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
