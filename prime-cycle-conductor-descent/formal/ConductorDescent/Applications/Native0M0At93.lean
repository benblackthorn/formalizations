module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 93 through 140

The first moment is (0, 0). Check 1,391,440 representatives
in 12 separate comparisons for a total weight of 2,377,084.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 0 0 93 4 197344 := by
  refine verified (eval% ((delta% proposal) 0 0 93 4)) ?_
  decide +kernel

private theorem part2 : Window 0 0 97 4 199124 := by
  refine verified (eval% ((delta% proposal) 0 0 97 4)) ?_
  decide +kernel

private theorem part3 : Window 0 0 101 4 198516 := by
  refine verified (eval% ((delta% proposal) 0 0 101 4)) ?_
  decide +kernel

private theorem part4 : Window 0 0 105 4 197000 := by
  refine verified (eval% ((delta% proposal) 0 0 105 4)) ?_
  decide +kernel

private theorem part5 : Window 0 0 109 4 198524 := by
  refine verified (eval% ((delta% proposal) 0 0 109 4)) ?_
  decide +kernel

private theorem part6 : Window 0 0 113 4 198520 := by
  refine verified (eval% ((delta% proposal) 0 0 113 4)) ?_
  decide +kernel

private theorem part7 : Window 0 0 117 4 198468 := by
  refine verified (eval% ((delta% proposal) 0 0 117 4)) ?_
  decide +kernel

private theorem part8 : Window 0 0 121 4 196136 := by
  refine verified (eval% ((delta% proposal) 0 0 121 4)) ?_
  decide +kernel

private theorem part9 : Window 0 0 125 4 198916 := by
  refine verified (eval% ((delta% proposal) 0 0 125 4)) ?_
  decide +kernel

private theorem part10 : Window 0 0 129 4 196512 := by
  refine verified (eval% ((delta% proposal) 0 0 129 4)) ?_
  decide +kernel

private theorem part11 : Window 0 0 133 4 199012 := by
  refine verified (eval% ((delta% proposal) 0 0 133 4)) ?_
  decide +kernel

private theorem part12 : Window 0 0 137 4 199012 := by
  refine verified (eval% ((delta% proposal) 0 0 137 4)) ?_
  decide +kernel

theorem interval_0_0_93 : Window 0 0 93 48 2377084 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
