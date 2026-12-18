module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 44

The first moment is (0, 0). Check 1,379,136 representatives
in 12 separate comparisons for a total weight of 2,293,340.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 0 0 0 3 148568 := by
  refine verified (eval% ((delta% proposal) 0 0 0 3)) ?_
  decide +kernel

private theorem part2 : Window 0 0 3 3 176304 := by
  refine verified (eval% ((delta% proposal) 0 0 3 3)) ?_
  decide +kernel

private theorem part3 : Window 0 0 6 3 176304 := by
  refine verified (eval% ((delta% proposal) 0 0 6 3)) ?_
  decide +kernel

private theorem part4 : Window 0 0 9 4 205892 := by
  refine verified (eval% ((delta% proposal) 0 0 9 4)) ?_
  decide +kernel

private theorem part5 : Window 0 0 13 4 199408 := by
  refine verified (eval% ((delta% proposal) 0 0 13 4)) ?_
  decide +kernel

private theorem part6 : Window 0 0 17 4 196920 := by
  refine verified (eval% ((delta% proposal) 0 0 17 4)) ?_
  decide +kernel

private theorem part7 : Window 0 0 21 4 198432 := by
  refine verified (eval% ((delta% proposal) 0 0 21 4)) ?_
  decide +kernel

private theorem part8 : Window 0 0 25 4 198316 := by
  refine verified (eval% ((delta% proposal) 0 0 25 4)) ?_
  decide +kernel

private theorem part9 : Window 0 0 29 4 196768 := by
  refine verified (eval% ((delta% proposal) 0 0 29 4)) ?_
  decide +kernel

private theorem part10 : Window 0 0 33 4 198292 := by
  refine verified (eval% ((delta% proposal) 0 0 33 4)) ?_
  decide +kernel

private theorem part11 : Window 0 0 37 4 199296 := by
  refine verified (eval% ((delta% proposal) 0 0 37 4)) ?_
  decide +kernel

private theorem part12 : Window 0 0 41 4 198840 := by
  refine verified (eval% ((delta% proposal) 0 0 41 4)) ?_
  decide +kernel

theorem interval_0_0_0 : Window 0 0 0 45 2293340 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
