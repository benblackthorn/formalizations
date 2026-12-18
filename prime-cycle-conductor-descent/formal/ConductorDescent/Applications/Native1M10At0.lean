module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 0 through 47

The first moment is (1, 10). Check 1,396,682 representatives
in 12 separate comparisons for a total weight of 2,417,302.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 10 0 4 182290 := by
  refine verified (eval% ((delta% proposal) 1 10 0 4)) ?_
  decide +kernel

private theorem part2 : Window 1 10 4 4 208974 := by
  refine verified (eval% ((delta% proposal) 1 10 4 4)) ?_
  decide +kernel

private theorem part3 : Window 1 10 8 4 208964 := by
  refine verified (eval% ((delta% proposal) 1 10 8 4)) ?_
  decide +kernel

private theorem part4 : Window 1 10 12 4 208156 := by
  refine verified (eval% ((delta% proposal) 1 10 12 4)) ?_
  decide +kernel

private theorem part5 : Window 1 10 16 4 209764 := by
  refine verified (eval% ((delta% proposal) 1 10 16 4)) ?_
  decide +kernel

private theorem part6 : Window 1 10 20 4 208118 := by
  refine verified (eval% ((delta% proposal) 1 10 20 4)) ?_
  decide +kernel

private theorem part7 : Window 1 10 24 4 208054 := by
  refine verified (eval% ((delta% proposal) 1 10 24 4)) ?_
  decide +kernel

private theorem part8 : Window 1 10 28 4 200714 := by
  refine verified (eval% ((delta% proposal) 1 10 28 4)) ?_
  decide +kernel

private theorem part9 : Window 1 10 32 4 196246 := by
  refine verified (eval% ((delta% proposal) 1 10 32 4)) ?_
  decide +kernel

private theorem part10 : Window 1 10 36 4 193656 := by
  refine verified (eval% ((delta% proposal) 1 10 36 4)) ?_
  decide +kernel

private theorem part11 : Window 1 10 40 4 195011 := by
  refine verified (eval% ((delta% proposal) 1 10 40 4)) ?_
  decide +kernel

private theorem part12 : Window 1 10 44 4 197355 := by
  refine verified (eval% ((delta% proposal) 1 10 44 4)) ?_
  decide +kernel

theorem interval_1_10_0 : Window 1 10 0 48 2417302 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
