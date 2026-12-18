module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 49 through 96

The first moment is (1, 7). Check 1,385,072 representatives
in 12 separate comparisons for a total weight of 2,380,749.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 7 49 4 194247 := by
  refine verified (eval% ((delta% proposal) 1 7 49 4)) ?_
  decide +kernel

private theorem part2 : Window 1 7 53 4 193261 := by
  refine verified (eval% ((delta% proposal) 1 7 53 4)) ?_
  decide +kernel

private theorem part3 : Window 1 7 57 4 194763 := by
  refine verified (eval% ((delta% proposal) 1 7 57 4)) ?_
  decide +kernel

private theorem part4 : Window 1 7 61 4 195934 := by
  refine verified (eval% ((delta% proposal) 1 7 61 4)) ?_
  decide +kernel

private theorem part5 : Window 1 7 65 4 194924 := by
  refine verified (eval% ((delta% proposal) 1 7 65 4)) ?_
  decide +kernel

private theorem part6 : Window 1 7 69 4 196169 := by
  refine verified (eval% ((delta% proposal) 1 7 69 4)) ?_
  decide +kernel

private theorem part7 : Window 1 7 73 4 193947 := by
  refine verified (eval% ((delta% proposal) 1 7 73 4)) ?_
  decide +kernel

private theorem part8 : Window 1 7 77 4 197211 := by
  refine verified (eval% ((delta% proposal) 1 7 77 4)) ?_
  decide +kernel

private theorem part9 : Window 1 7 81 4 197327 := by
  refine verified (eval% ((delta% proposal) 1 7 81 4)) ?_
  decide +kernel

private theorem part10 : Window 1 7 85 4 204202 := by
  refine verified (eval% ((delta% proposal) 1 7 85 4)) ?_
  decide +kernel

private theorem part11 : Window 1 7 89 4 209636 := by
  refine verified (eval% ((delta% proposal) 1 7 89 4)) ?_
  decide +kernel

private theorem part12 : Window 1 7 93 4 209128 := by
  refine verified (eval% ((delta% proposal) 1 7 93 4)) ?_
  decide +kernel

theorem interval_1_7_49 : Window 1 7 49 48 2380749 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
