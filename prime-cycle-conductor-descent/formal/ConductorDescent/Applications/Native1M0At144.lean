module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 144 through 180

The first moment is (1, 0). Check 1,062,246 representatives
in 10 separate comparisons for a total weight of 1,817,610.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 0 144 4 195982 := by
  refine verified (eval% ((delta% proposal) 1 0 144 4)) ?_
  decide +kernel

private theorem part2 : Window 1 0 148 4 194084 := by
  refine verified (eval% ((delta% proposal) 1 0 148 4)) ?_
  decide +kernel

private theorem part3 : Window 1 0 152 4 197742 := by
  refine verified (eval% ((delta% proposal) 1 0 152 4)) ?_
  decide +kernel

private theorem part4 : Window 1 0 156 4 198630 := by
  refine verified (eval% ((delta% proposal) 1 0 156 4)) ?_
  decide +kernel

private theorem part5 : Window 1 0 160 4 196774 := by
  refine verified (eval% ((delta% proposal) 1 0 160 4)) ?_
  decide +kernel

private theorem part6 : Window 1 0 164 4 196482 := by
  refine verified (eval% ((delta% proposal) 1 0 164 4)) ?_
  decide +kernel

private theorem part7 : Window 1 0 168 4 194790 := by
  refine verified (eval% ((delta% proposal) 1 0 168 4)) ?_
  decide +kernel

private theorem part8 : Window 1 0 172 4 197882 := by
  refine verified (eval% ((delta% proposal) 1 0 172 4)) ?_
  decide +kernel

private theorem part9 : Window 1 0 176 4 196064 := by
  refine verified (eval% ((delta% proposal) 1 0 176 4)) ?_
  decide +kernel

private theorem part10 : Window 1 0 180 1 49180 := by
  refine verified (eval% ((delta% proposal) 1 0 180 1)) ?_
  decide +kernel

theorem interval_1_0_144 : Window 1 0 144 37 1817610 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join part10
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
