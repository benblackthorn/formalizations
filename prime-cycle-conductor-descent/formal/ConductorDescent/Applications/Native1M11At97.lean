module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 97 through 144

The first moment is (1, 11). Check 1,339,402 representatives
in 12 separate comparisons for a total weight of 2,263,029.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 11 97 4 179659 := by
  refine verified (eval% ((delta% proposal) 1 11 97 4)) ?_
  decide +kernel

private theorem part2 : Window 1 11 101 4 183075 := by
  refine verified (eval% ((delta% proposal) 1 11 101 4)) ?_
  decide +kernel

private theorem part3 : Window 1 11 105 4 181579 := by
  refine verified (eval% ((delta% proposal) 1 11 105 4)) ?_
  decide +kernel

private theorem part4 : Window 1 11 109 4 181845 := by
  refine verified (eval% ((delta% proposal) 1 11 109 4)) ?_
  decide +kernel

private theorem part5 : Window 1 11 113 4 183943 := by
  refine verified (eval% ((delta% proposal) 1 11 113 4)) ?_
  decide +kernel

private theorem part6 : Window 1 11 117 4 180666 := by
  refine verified (eval% ((delta% proposal) 1 11 117 4)) ?_
  decide +kernel

private theorem part7 : Window 1 11 121 4 184190 := by
  refine verified (eval% ((delta% proposal) 1 11 121 4)) ?_
  decide +kernel

private theorem part8 : Window 1 11 125 4 194759 := by
  refine verified (eval% ((delta% proposal) 1 11 125 4)) ?_
  decide +kernel

private theorem part9 : Window 1 11 129 4 193734 := by
  refine verified (eval% ((delta% proposal) 1 11 129 4)) ?_
  decide +kernel

private theorem part10 : Window 1 11 133 4 197918 := by
  refine verified (eval% ((delta% proposal) 1 11 133 4)) ?_
  decide +kernel

private theorem part11 : Window 1 11 137 4 195373 := by
  refine verified (eval% ((delta% proposal) 1 11 137 4)) ?_
  decide +kernel

private theorem part12 : Window 1 11 141 4 206288 := by
  refine verified (eval% ((delta% proposal) 1 11 141 4)) ?_
  decide +kernel

theorem interval_1_11_97 : Window 1 11 97 48 2263029 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
