module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 44 through 90

The first moment is (1, 1). Check 1,397,515 representatives
in 12 separate comparisons for a total weight of 2,400,856.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 1 44 3 165790 := by
  refine verified (eval% ((delta% proposal) 1 1 44 3)) ?_
  decide +kernel

private theorem part2 : Window 1 1 47 4 201783 := by
  refine verified (eval% ((delta% proposal) 1 1 47 4)) ?_
  decide +kernel

private theorem part3 : Window 1 1 51 4 194366 := by
  refine verified (eval% ((delta% proposal) 1 1 51 4)) ?_
  decide +kernel

private theorem part4 : Window 1 1 55 4 195395 := by
  refine verified (eval% ((delta% proposal) 1 1 55 4)) ?_
  decide +kernel

private theorem part5 : Window 1 1 59 4 196143 := by
  refine verified (eval% ((delta% proposal) 1 1 59 4)) ?_
  decide +kernel

private theorem part6 : Window 1 1 63 4 195619 := by
  refine verified (eval% ((delta% proposal) 1 1 63 4)) ?_
  decide +kernel

private theorem part7 : Window 1 1 67 4 207542 := by
  refine verified (eval% ((delta% proposal) 1 1 67 4)) ?_
  decide +kernel

private theorem part8 : Window 1 1 71 4 208748 := by
  refine verified (eval% ((delta% proposal) 1 1 71 4)) ?_
  decide +kernel

private theorem part9 : Window 1 1 75 4 208446 := by
  refine verified (eval% ((delta% proposal) 1 1 75 4)) ?_
  decide +kernel

private theorem part10 : Window 1 1 79 4 208304 := by
  refine verified (eval% ((delta% proposal) 1 1 79 4)) ?_
  decide +kernel

private theorem part11 : Window 1 1 83 4 209360 := by
  refine verified (eval% ((delta% proposal) 1 1 83 4)) ?_
  decide +kernel

private theorem part12 : Window 1 1 87 4 209360 := by
  refine verified (eval% ((delta% proposal) 1 1 87 4)) ?_
  decide +kernel

theorem interval_1_1_44 : Window 1 1 44 47 2400856 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
