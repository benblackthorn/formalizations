module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 49 through 96

The first moment is (1, 11). Check 1,378,717 representatives
in 12 separate comparisons for a total weight of 2,367,685.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 11 49 4 209138 := by
  refine verified (eval% ((delta% proposal) 1 11 49 4)) ?_
  decide +kernel

private theorem part2 : Window 1 11 53 4 208140 := by
  refine verified (eval% ((delta% proposal) 1 11 53 4)) ?_
  decide +kernel

private theorem part3 : Window 1 11 57 4 208940 := by
  refine verified (eval% ((delta% proposal) 1 11 57 4)) ?_
  decide +kernel

private theorem part4 : Window 1 11 61 4 208716 := by
  refine verified (eval% ((delta% proposal) 1 11 61 4)) ?_
  decide +kernel

private theorem part5 : Window 1 11 65 4 200796 := by
  refine verified (eval% ((delta% proposal) 1 11 65 4)) ?_
  decide +kernel

private theorem part6 : Window 1 11 69 4 193482 := by
  refine verified (eval% ((delta% proposal) 1 11 69 4)) ?_
  decide +kernel

private theorem part7 : Window 1 11 73 4 196341 := by
  refine verified (eval% ((delta% proposal) 1 11 73 4)) ?_
  decide +kernel

private theorem part8 : Window 1 11 77 4 196991 := by
  refine verified (eval% ((delta% proposal) 1 11 77 4)) ?_
  decide +kernel

private theorem part9 : Window 1 11 81 4 195795 := by
  refine verified (eval% ((delta% proposal) 1 11 81 4)) ?_
  decide +kernel

private theorem part10 : Window 1 11 85 4 186681 := by
  refine verified (eval% ((delta% proposal) 1 11 85 4)) ?_
  decide +kernel

private theorem part11 : Window 1 11 89 4 180313 := by
  refine verified (eval% ((delta% proposal) 1 11 89 4)) ?_
  decide +kernel

private theorem part12 : Window 1 11 93 4 182352 := by
  refine verified (eval% ((delta% proposal) 1 11 93 4)) ?_
  decide +kernel

theorem interval_1_11_49 : Window 1 11 49 48 2367685 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
