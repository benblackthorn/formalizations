module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 144 through 180

The first moment is (1, 4). Check 1,082,411 representatives
in 10 separate comparisons for a total weight of 1,868,153.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 4 144 4 208702 := by
  refine verified (eval% ((delta% proposal) 1 4 144 4)) ?_
  decide +kernel

private theorem part2 : Window 1 4 148 4 209490 := by
  refine verified (eval% ((delta% proposal) 1 4 148 4)) ?_
  decide +kernel

private theorem part3 : Window 1 4 152 4 209132 := by
  refine verified (eval% ((delta% proposal) 1 4 152 4)) ?_
  decide +kernel

private theorem part4 : Window 1 4 156 4 208490 := by
  refine verified (eval% ((delta% proposal) 1 4 156 4)) ?_
  decide +kernel

private theorem part5 : Window 1 4 160 4 202846 := by
  refine verified (eval% ((delta% proposal) 1 4 160 4)) ?_
  decide +kernel

private theorem part6 : Window 1 4 164 4 194244 := by
  refine verified (eval% ((delta% proposal) 1 4 164 4)) ?_
  decide +kernel

private theorem part7 : Window 1 4 168 4 195999 := by
  refine verified (eval% ((delta% proposal) 1 4 168 4)) ?_
  decide +kernel

private theorem part8 : Window 1 4 172 4 194417 := by
  refine verified (eval% ((delta% proposal) 1 4 172 4)) ?_
  decide +kernel

private theorem part9 : Window 1 4 176 4 195623 := by
  refine verified (eval% ((delta% proposal) 1 4 176 4)) ?_
  decide +kernel

private theorem part10 : Window 1 4 180 1 49210 := by
  refine verified (eval% ((delta% proposal) 1 4 180 1)) ?_
  decide +kernel

theorem interval_1_4_144 : Window 1 4 144 37 1868153 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join part10
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
