module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 47

The first moment is (1, 4). Check 1,444,242 representatives
in 12 separate comparisons for a total weight of 2,410,541.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 4 0 4 183332 := by
  refine verified (eval% ((delta% proposal) 1 4 0 4)) ?_
  decide +kernel

private theorem part2 : Window 1 4 4 4 208460 := by
  refine verified (eval% ((delta% proposal) 1 4 4 4)) ?_
  decide +kernel

private theorem part3 : Window 1 4 8 4 202439 := by
  refine verified (eval% ((delta% proposal) 1 4 8 4)) ?_
  decide +kernel

private theorem part4 : Window 1 4 12 4 195794 := by
  refine verified (eval% ((delta% proposal) 1 4 12 4)) ?_
  decide +kernel

private theorem part5 : Window 1 4 16 4 195928 := by
  refine verified (eval% ((delta% proposal) 1 4 16 4)) ?_
  decide +kernel

private theorem part6 : Window 1 4 20 4 197061 := by
  refine verified (eval% ((delta% proposal) 1 4 20 4)) ?_
  decide +kernel

private theorem part7 : Window 1 4 24 4 195292 := by
  refine verified (eval% ((delta% proposal) 1 4 24 4)) ?_
  decide +kernel

private theorem part8 : Window 1 4 28 4 204618 := by
  refine verified (eval% ((delta% proposal) 1 4 28 4)) ?_
  decide +kernel

private theorem part9 : Window 1 4 32 4 207756 := by
  refine verified (eval% ((delta% proposal) 1 4 32 4)) ?_
  decide +kernel

private theorem part10 : Window 1 4 36 4 207424 := by
  refine verified (eval% ((delta% proposal) 1 4 36 4)) ?_
  decide +kernel

private theorem part11 : Window 1 4 40 4 205770 := by
  refine verified (eval% ((delta% proposal) 1 4 40 4)) ?_
  decide +kernel

private theorem part12 : Window 1 4 44 4 206667 := by
  refine verified (eval% ((delta% proposal) 1 4 44 4)) ?_
  decide +kernel

theorem interval_1_4_0 : Window 1 4 0 48 2410541 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
