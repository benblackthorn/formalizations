module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 48 through 95

The first moment is (1, 5). Check 1,352,896 representatives
in 12 separate comparisons for a total weight of 2,308,615.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 5 48 4 194185 := by
  refine verified (eval% ((delta% proposal) 1 5 48 4)) ?_
  decide +kernel

private theorem part2 : Window 1 5 52 4 195005 := by
  refine verified (eval% ((delta% proposal) 1 5 52 4)) ?_
  decide +kernel

private theorem part3 : Window 1 5 56 4 195992 := by
  refine verified (eval% ((delta% proposal) 1 5 56 4)) ?_
  decide +kernel

private theorem part4 : Window 1 5 60 4 195817 := by
  refine verified (eval% ((delta% proposal) 1 5 60 4)) ?_
  decide +kernel

private theorem part5 : Window 1 5 64 4 195585 := by
  refine verified (eval% ((delta% proposal) 1 5 64 4)) ?_
  decide +kernel

private theorem part6 : Window 1 5 68 4 196031 := by
  refine verified (eval% ((delta% proposal) 1 5 68 4)) ?_
  decide +kernel

private theorem part7 : Window 1 5 72 4 193916 := by
  refine verified (eval% ((delta% proposal) 1 5 72 4)) ?_
  decide +kernel

private theorem part8 : Window 1 5 76 4 194178 := by
  refine verified (eval% ((delta% proposal) 1 5 76 4)) ?_
  decide +kernel

private theorem part9 : Window 1 5 80 4 195762 := by
  refine verified (eval% ((delta% proposal) 1 5 80 4)) ?_
  decide +kernel

private theorem part10 : Window 1 5 84 4 187180 := by
  refine verified (eval% ((delta% proposal) 1 5 84 4)) ?_
  decide +kernel

private theorem part11 : Window 1 5 88 4 182351 := by
  refine verified (eval% ((delta% proposal) 1 5 88 4)) ?_
  decide +kernel

private theorem part12 : Window 1 5 92 4 182613 := by
  refine verified (eval% ((delta% proposal) 1 5 92 4)) ?_
  decide +kernel

theorem interval_1_5_48 : Window 1 5 48 48 2308615 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
