module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 144 through 180

The first moment is (1, 5). Check 1,058,394 representatives
in 10 separate comparisons for a total weight of 1,811,969.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 5 144 4 180497 := by
  refine verified (eval% ((delta% proposal) 1 5 144 4)) ?_
  decide +kernel

private theorem part2 : Window 1 5 148 4 182924 := by
  refine verified (eval% ((delta% proposal) 1 5 148 4)) ?_
  decide +kernel

private theorem part3 : Window 1 5 152 4 182124 := by
  refine verified (eval% ((delta% proposal) 1 5 152 4)) ?_
  decide +kernel

private theorem part4 : Window 1 5 156 4 180729 := by
  refine verified (eval% ((delta% proposal) 1 5 156 4)) ?_
  decide +kernel

private theorem part5 : Window 1 5 160 4 196047 := by
  refine verified (eval% ((delta% proposal) 1 5 160 4)) ?_
  decide +kernel

private theorem part6 : Window 1 5 164 4 210528 := by
  refine verified (eval% ((delta% proposal) 1 5 164 4)) ?_
  decide +kernel

private theorem part7 : Window 1 5 168 4 209504 := by
  refine verified (eval% ((delta% proposal) 1 5 168 4)) ?_
  decide +kernel

private theorem part8 : Window 1 5 172 4 208586 := by
  refine verified (eval% ((delta% proposal) 1 5 172 4)) ?_
  decide +kernel

private theorem part9 : Window 1 5 176 4 208762 := by
  refine verified (eval% ((delta% proposal) 1 5 176 4)) ?_
  decide +kernel

private theorem part10 : Window 1 5 180 1 52268 := by
  refine verified (eval% ((delta% proposal) 1 5 180 1)) ?_
  decide +kernel

theorem interval_1_5_144 : Window 1 5 144 37 1811969 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join part10
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
