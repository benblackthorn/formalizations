module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 48 through 95

The first moment is (1, 4). Check 1,327,705 representatives
in 12 separate comparisons for a total weight of 2,246,680.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 4 48 4 195015 := by
  refine verified (eval% ((delta% proposal) 1 4 48 4)) ?_
  decide +kernel

private theorem part2 : Window 1 4 52 4 196202 := by
  refine verified (eval% ((delta% proposal) 1 4 52 4)) ?_
  decide +kernel

private theorem part3 : Window 1 4 56 4 196164 := by
  refine verified (eval% ((delta% proposal) 1 4 56 4)) ?_
  decide +kernel

private theorem part4 : Window 1 4 60 4 196007 := by
  refine verified (eval% ((delta% proposal) 1 4 60 4)) ?_
  decide +kernel

private theorem part5 : Window 1 4 64 4 190350 := by
  refine verified (eval% ((delta% proposal) 1 4 64 4)) ?_
  decide +kernel

private theorem part6 : Window 1 4 68 4 180781 := by
  refine verified (eval% ((delta% proposal) 1 4 68 4)) ?_
  decide +kernel

private theorem part7 : Window 1 4 72 4 181739 := by
  refine verified (eval% ((delta% proposal) 1 4 72 4)) ?_
  decide +kernel

private theorem part8 : Window 1 4 76 4 181427 := by
  refine verified (eval% ((delta% proposal) 1 4 76 4)) ?_
  decide +kernel

private theorem part9 : Window 1 4 80 4 183009 := by
  refine verified (eval% ((delta% proposal) 1 4 80 4)) ?_
  decide +kernel

private theorem part10 : Window 1 4 84 4 183196 := by
  refine verified (eval% ((delta% proposal) 1 4 84 4)) ?_
  decide +kernel

private theorem part11 : Window 1 4 88 4 181521 := by
  refine verified (eval% ((delta% proposal) 1 4 88 4)) ?_
  decide +kernel

private theorem part12 : Window 1 4 92 4 181269 := by
  refine verified (eval% ((delta% proposal) 1 4 92 4)) ?_
  decide +kernel

theorem interval_1_4_48 : Window 1 4 48 48 2246680 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
