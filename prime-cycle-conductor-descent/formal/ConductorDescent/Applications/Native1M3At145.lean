module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 145 through 180

The first moment is (1, 3). Check 1,101,075 representatives
in 11 separate comparisons for a total weight of 1,817,436.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 3 145 4 181599 := by
  refine verified (eval% ((delta% proposal) 1 3 145 4)) ?_
  decide +kernel

private theorem part2 : Window 1 3 149 4 181116 := by
  refine verified (eval% ((delta% proposal) 1 3 149 4)) ?_
  decide +kernel

private theorem part3 : Window 1 3 153 4 180473 := by
  refine verified (eval% ((delta% proposal) 1 3 153 4)) ?_
  decide +kernel

private theorem part4 : Window 1 3 157 4 181992 := by
  refine verified (eval% ((delta% proposal) 1 3 157 4)) ?_
  decide +kernel

private theorem part5 : Window 1 3 161 4 211454 := by
  refine verified (eval% ((delta% proposal) 1 3 161 4)) ?_
  decide +kernel

private theorem part6 : Window 1 3 165 3 166128 := by
  refine verified (eval% ((delta% proposal) 1 3 165 3)) ?_
  decide +kernel

private theorem part7 : Window 1 3 168 3 164850 := by
  refine verified (eval% ((delta% proposal) 1 3 168 3)) ?_
  decide +kernel

private theorem part8 : Window 1 3 171 3 166222 := by
  refine verified (eval% ((delta% proposal) 1 3 171 3)) ?_
  decide +kernel

private theorem part9 : Window 1 3 174 3 164170 := by
  refine verified (eval% ((delta% proposal) 1 3 174 3)) ?_
  decide +kernel

private theorem part10 : Window 1 3 177 3 164792 := by
  refine verified (eval% ((delta% proposal) 1 3 177 3)) ?_
  decide +kernel

private theorem part11 : Window 1 3 180 1 54640 := by
  refine verified (eval% ((delta% proposal) 1 3 180 1)) ?_
  decide +kernel

theorem interval_1_3_145 : Window 1 3 145 36 1817436 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join part11)
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
