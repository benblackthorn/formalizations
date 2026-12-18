module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 140 through 180

The first moment is (1, 7). Check 1,184,003 representatives
in 11 separate comparisons for a total weight of 2,019,230.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 7 140 4 217794 := by
  refine verified (eval% ((delta% proposal) 1 7 140 4)) ?_
  decide +kernel

private theorem part2 : Window 1 7 144 4 207220 := by
  refine verified (eval% ((delta% proposal) 1 7 144 4)) ?_
  decide +kernel

private theorem part3 : Window 1 7 148 4 208138 := by
  refine verified (eval% ((delta% proposal) 1 7 148 4)) ?_
  decide +kernel

private theorem part4 : Window 1 7 152 4 209520 := by
  refine verified (eval% ((delta% proposal) 1 7 152 4)) ?_
  decide +kernel

private theorem part5 : Window 1 7 156 4 209818 := by
  refine verified (eval% ((delta% proposal) 1 7 156 4)) ?_
  decide +kernel

private theorem part6 : Window 1 7 160 4 194818 := by
  refine verified (eval% ((delta% proposal) 1 7 160 4)) ?_
  decide +kernel

private theorem part7 : Window 1 7 164 4 182199 := by
  refine verified (eval% ((delta% proposal) 1 7 164 4)) ?_
  decide +kernel

private theorem part8 : Window 1 7 168 4 180923 := by
  refine verified (eval% ((delta% proposal) 1 7 168 4)) ?_
  decide +kernel

private theorem part9 : Window 1 7 172 4 181434 := by
  refine verified (eval% ((delta% proposal) 1 7 172 4)) ?_
  decide +kernel

private theorem part10 : Window 1 7 176 4 181825 := by
  refine verified (eval% ((delta% proposal) 1 7 176 4)) ?_
  decide +kernel

private theorem part11 : Window 1 7 180 1 45541 := by
  refine verified (eval% ((delta% proposal) 1 7 180 1)) ?_
  decide +kernel

theorem interval_1_7_140 : Window 1 7 140 41 2019230 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join part11)
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
