module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 140 through 180

The first moment is (1, 13). Check 1,172,510 representatives
in 11 separate comparisons for a total weight of 2,010,069.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 13 140 4 205601 := by
  refine verified (eval% ((delta% proposal) 1 13 140 4)) ?_
  decide +kernel

private theorem part2 : Window 1 13 144 4 196560 := by
  refine verified (eval% ((delta% proposal) 1 13 144 4)) ?_
  decide +kernel

private theorem part3 : Window 1 13 148 4 195528 := by
  refine verified (eval% ((delta% proposal) 1 13 148 4)) ?_
  decide +kernel

private theorem part4 : Window 1 13 152 4 194478 := by
  refine verified (eval% ((delta% proposal) 1 13 152 4)) ?_
  decide +kernel

private theorem part5 : Window 1 13 156 4 195359 := by
  refine verified (eval% ((delta% proposal) 1 13 156 4)) ?_
  decide +kernel

private theorem part6 : Window 1 13 160 4 193638 := by
  refine verified (eval% ((delta% proposal) 1 13 160 4)) ?_
  decide +kernel

private theorem part7 : Window 1 13 164 4 195863 := by
  refine verified (eval% ((delta% proposal) 1 13 164 4)) ?_
  decide +kernel

private theorem part8 : Window 1 13 168 4 193481 := by
  refine verified (eval% ((delta% proposal) 1 13 168 4)) ?_
  decide +kernel

private theorem part9 : Window 1 13 172 4 192865 := by
  refine verified (eval% ((delta% proposal) 1 13 172 4)) ?_
  decide +kernel

private theorem part10 : Window 1 13 176 4 196831 := by
  refine verified (eval% ((delta% proposal) 1 13 176 4)) ?_
  decide +kernel

private theorem part11 : Window 1 13 180 1 49865 := by
  refine verified (eval% ((delta% proposal) 1 13 180 1)) ?_
  decide +kernel

theorem interval_1_13_140 : Window 1 13 140 41 2010069 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join part11)
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
