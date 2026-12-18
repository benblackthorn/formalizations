module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 144 through 180

The first moment is (1, 10). Check 1,056,246 representatives
in 10 separate comparisons for a total weight of 1,808,354.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 10 144 4 195718 := by
  refine verified (eval% ((delta% proposal) 1 10 144 4)) ?_
  decide +kernel

private theorem part2 : Window 1 10 148 4 196341 := by
  refine verified (eval% ((delta% proposal) 1 10 148 4)) ?_
  decide +kernel

private theorem part3 : Window 1 10 152 4 196404 := by
  refine verified (eval% ((delta% proposal) 1 10 152 4)) ?_
  decide +kernel

private theorem part4 : Window 1 10 156 4 194498 := by
  refine verified (eval% ((delta% proposal) 1 10 156 4)) ?_
  decide +kernel

private theorem part5 : Window 1 10 160 4 195656 := by
  refine verified (eval% ((delta% proposal) 1 10 160 4)) ?_
  decide +kernel

private theorem part6 : Window 1 10 164 4 194466 := by
  refine verified (eval% ((delta% proposal) 1 10 164 4)) ?_
  decide +kernel

private theorem part7 : Window 1 10 168 4 195351 := by
  refine verified (eval% ((delta% proposal) 1 10 168 4)) ?_
  decide +kernel

private theorem part8 : Window 1 10 172 4 197666 := by
  refine verified (eval% ((delta% proposal) 1 10 172 4)) ?_
  decide +kernel

private theorem part9 : Window 1 10 176 4 193826 := by
  refine verified (eval% ((delta% proposal) 1 10 176 4)) ?_
  decide +kernel

private theorem part10 : Window 1 10 180 1 48428 := by
  refine verified (eval% ((delta% proposal) 1 10 180 1)) ?_
  decide +kernel

theorem interval_1_10_144 : Window 1 10 144 37 1808354 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join part10
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
