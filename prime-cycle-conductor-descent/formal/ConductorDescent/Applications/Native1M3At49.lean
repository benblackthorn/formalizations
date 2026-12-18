module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 49 through 96

The first moment is (1, 3). Check 1,368,402 representatives
in 12 separate comparisons for a total weight of 2,343,191.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 3 49 4 195795 := by
  refine verified (eval% ((delta% proposal) 1 3 49 4)) ?_
  decide +kernel

private theorem part2 : Window 1 3 53 4 194139 := by
  refine verified (eval% ((delta% proposal) 1 3 53 4)) ?_
  decide +kernel

private theorem part3 : Window 1 3 57 4 197026 := by
  refine verified (eval% ((delta% proposal) 1 3 57 4)) ?_
  decide +kernel

private theorem part4 : Window 1 3 61 4 195308 := by
  refine verified (eval% ((delta% proposal) 1 3 61 4)) ?_
  decide +kernel

private theorem part5 : Window 1 3 65 4 196802 := by
  refine verified (eval% ((delta% proposal) 1 3 65 4)) ?_
  decide +kernel

private theorem part6 : Window 1 3 69 4 195179 := by
  refine verified (eval% ((delta% proposal) 1 3 69 4)) ?_
  decide +kernel

private theorem part7 : Window 1 3 73 4 193830 := by
  refine verified (eval% ((delta% proposal) 1 3 73 4)) ?_
  decide +kernel

private theorem part8 : Window 1 3 77 4 194825 := by
  refine verified (eval% ((delta% proposal) 1 3 77 4)) ?_
  decide +kernel

private theorem part9 : Window 1 3 81 4 195393 := by
  refine verified (eval% ((delta% proposal) 1 3 81 4)) ?_
  decide +kernel

private theorem part10 : Window 1 3 85 4 194594 := by
  refine verified (eval% ((delta% proposal) 1 3 85 4)) ?_
  decide +kernel

private theorem part11 : Window 1 3 89 4 195035 := by
  refine verified (eval% ((delta% proposal) 1 3 89 4)) ?_
  decide +kernel

private theorem part12 : Window 1 3 93 4 195265 := by
  refine verified (eval% ((delta% proposal) 1 3 93 4)) ?_
  decide +kernel

theorem interval_1_3_49 : Window 1 3 49 48 2343191 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
