module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 144 through 180

The first moment is (1, 2). Check 1,030,559 representatives
in 10 separate comparisons for a total weight of 1,746,354.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 2 144 4 194053 := by
  refine verified (eval% ((delta% proposal) 1 2 144 4)) ?_
  decide +kernel

private theorem part2 : Window 1 2 148 4 196151 := by
  refine verified (eval% ((delta% proposal) 1 2 148 4)) ?_
  decide +kernel

private theorem part3 : Window 1 2 152 4 195374 := by
  refine verified (eval% ((delta% proposal) 1 2 152 4)) ?_
  decide +kernel

private theorem part4 : Window 1 2 156 4 198028 := by
  refine verified (eval% ((delta% proposal) 1 2 156 4)) ?_
  decide +kernel

private theorem part5 : Window 1 2 160 4 188968 := by
  refine verified (eval% ((delta% proposal) 1 2 160 4)) ?_
  decide +kernel

private theorem part6 : Window 1 2 164 4 183084 := by
  refine verified (eval% ((delta% proposal) 1 2 164 4)) ?_
  decide +kernel

private theorem part7 : Window 1 2 168 4 183614 := by
  refine verified (eval% ((delta% proposal) 1 2 168 4)) ?_
  decide +kernel

private theorem part8 : Window 1 2 172 4 181185 := by
  refine verified (eval% ((delta% proposal) 1 2 172 4)) ?_
  decide +kernel

private theorem part9 : Window 1 2 176 4 180290 := by
  refine verified (eval% ((delta% proposal) 1 2 176 4)) ?_
  decide +kernel

private theorem part10 : Window 1 2 180 1 45607 := by
  refine verified (eval% ((delta% proposal) 1 2 180 1)) ?_
  decide +kernel

theorem interval_1_2_144 : Window 1 2 144 37 1746354 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join part10
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
