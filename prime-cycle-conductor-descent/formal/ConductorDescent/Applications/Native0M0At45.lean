module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 45 through 92

The first moment is (0, 0). Check 1,387,972 representatives
in 12 separate comparisons for a total weight of 2,372,620.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 0 0 45 4 195452 := by
  refine verified (eval% ((delta% proposal) 0 0 45 4)) ?_
  decide +kernel

private theorem part2 : Window 0 0 49 4 197804 := by
  refine verified (eval% ((delta% proposal) 0 0 49 4)) ?_
  decide +kernel

private theorem part3 : Window 0 0 53 4 196340 := by
  refine verified (eval% ((delta% proposal) 0 0 53 4)) ?_
  decide +kernel

private theorem part4 : Window 0 0 57 4 199040 := by
  refine verified (eval% ((delta% proposal) 0 0 57 4)) ?_
  decide +kernel

private theorem part5 : Window 0 0 61 4 199408 := by
  refine verified (eval% ((delta% proposal) 0 0 61 4)) ?_
  decide +kernel

private theorem part6 : Window 0 0 65 4 197692 := by
  refine verified (eval% ((delta% proposal) 0 0 65 4)) ?_
  decide +kernel

private theorem part7 : Window 0 0 69 4 197392 := by
  refine verified (eval% ((delta% proposal) 0 0 69 4)) ?_
  decide +kernel

private theorem part8 : Window 0 0 73 4 199136 := by
  refine verified (eval% ((delta% proposal) 0 0 73 4)) ?_
  decide +kernel

private theorem part9 : Window 0 0 77 4 197684 := by
  refine verified (eval% ((delta% proposal) 0 0 77 4)) ?_
  decide +kernel

private theorem part10 : Window 0 0 81 4 197544 := by
  refine verified (eval% ((delta% proposal) 0 0 81 4)) ?_
  decide +kernel

private theorem part11 : Window 0 0 85 4 197204 := by
  refine verified (eval% ((delta% proposal) 0 0 85 4)) ?_
  decide +kernel

private theorem part12 : Window 0 0 89 4 197924 := by
  refine verified (eval% ((delta% proposal) 0 0 89 4)) ?_
  decide +kernel

theorem interval_0_0_45 : Window 0 0 45 48 2372620 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
