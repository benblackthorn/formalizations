module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 96 through 143

The first moment is (1, 0). Check 1,350,386 representatives
in 12 separate comparisons for a total weight of 2,294,628.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 0 96 4 195830 := by
  refine verified (eval% ((delta% proposal) 1 0 96 4)) ?_
  decide +kernel

private theorem part2 : Window 1 0 100 4 195774 := by
  refine verified (eval% ((delta% proposal) 1 0 100 4)) ?_
  decide +kernel

private theorem part3 : Window 1 0 104 4 195898 := by
  refine verified (eval% ((delta% proposal) 1 0 104 4)) ?_
  decide +kernel

private theorem part4 : Window 1 0 108 4 195928 := by
  refine verified (eval% ((delta% proposal) 1 0 108 4)) ?_
  decide +kernel

private theorem part5 : Window 1 0 112 4 197556 := by
  refine verified (eval% ((delta% proposal) 1 0 112 4)) ?_
  decide +kernel

private theorem part6 : Window 1 0 116 4 196324 := by
  refine verified (eval% ((delta% proposal) 1 0 116 4)) ?_
  decide +kernel

private theorem part7 : Window 1 0 120 4 197402 := by
  refine verified (eval% ((delta% proposal) 1 0 120 4)) ?_
  decide +kernel

private theorem part8 : Window 1 0 124 4 183726 := by
  refine verified (eval% ((delta% proposal) 1 0 124 4)) ?_
  decide +kernel

private theorem part9 : Window 1 0 128 4 183346 := by
  refine verified (eval% ((delta% proposal) 1 0 128 4)) ?_
  decide +kernel

private theorem part10 : Window 1 0 132 4 182074 := by
  refine verified (eval% ((delta% proposal) 1 0 132 4)) ?_
  decide +kernel

private theorem part11 : Window 1 0 136 4 182478 := by
  refine verified (eval% ((delta% proposal) 1 0 136 4)) ?_
  decide +kernel

private theorem part12 : Window 1 0 140 4 188292 := by
  refine verified (eval% ((delta% proposal) 1 0 140 4)) ?_
  decide +kernel

theorem interval_1_0_96 : Window 1 0 96 48 2294628 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
