module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 139 through 180

The first moment is (1, 1). Check 1,175,364 representatives
in 11 separate comparisons for a total weight of 1,991,889.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 1 139 4 195539 := by
  refine verified (eval% ((delta% proposal) 1 1 139 4)) ?_
  decide +kernel

private theorem part2 : Window 1 1 143 4 180830 := by
  refine verified (eval% ((delta% proposal) 1 1 143 4)) ?_
  decide +kernel

private theorem part3 : Window 1 1 147 4 183101 := by
  refine verified (eval% ((delta% proposal) 1 1 147 4)) ?_
  decide +kernel

private theorem part4 : Window 1 1 151 4 182265 := by
  refine verified (eval% ((delta% proposal) 1 1 151 4)) ?_
  decide +kernel

private theorem part5 : Window 1 1 155 4 182294 := by
  refine verified (eval% ((delta% proposal) 1 1 155 4)) ?_
  decide +kernel

private theorem part6 : Window 1 1 159 4 184329 := by
  refine verified (eval% ((delta% proposal) 1 1 159 4)) ?_
  decide +kernel

private theorem part7 : Window 1 1 163 4 196342 := by
  refine verified (eval% ((delta% proposal) 1 1 163 4)) ?_
  decide +kernel

private theorem part8 : Window 1 1 167 4 196885 := by
  refine verified (eval% ((delta% proposal) 1 1 167 4)) ?_
  decide +kernel

private theorem part9 : Window 1 1 171 4 195482 := by
  refine verified (eval% ((delta% proposal) 1 1 171 4)) ?_
  decide +kernel

private theorem part10 : Window 1 1 175 4 197457 := by
  refine verified (eval% ((delta% proposal) 1 1 175 4)) ?_
  decide +kernel

private theorem part11 : Window 1 1 179 2 97365 := by
  refine verified (eval% ((delta% proposal) 1 1 179 2)) ?_
  decide +kernel

theorem interval_1_1_139 : Window 1 1 139 42 1991889 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join part11)
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
