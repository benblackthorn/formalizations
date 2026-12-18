module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 145 through 180

The first moment is (1, 11). Check 1,120,266 representatives
in 11 separate comparisons for a total weight of 1,870,000.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 11 145 3 165340 := by
  refine verified (eval% ((delta% proposal) 1 11 145 3)) ?_
  decide +kernel

private theorem part2 : Window 1 11 148 3 166642 := by
  refine verified (eval% ((delta% proposal) 1 11 148 3)) ?_
  decide +kernel

private theorem part3 : Window 1 11 151 3 165578 := by
  refine verified (eval% ((delta% proposal) 1 11 151 3)) ?_
  decide +kernel

private theorem part4 : Window 1 11 154 3 165612 := by
  refine verified (eval% ((delta% proposal) 1 11 154 3)) ?_
  decide +kernel

private theorem part5 : Window 1 11 157 3 164892 := by
  refine verified (eval% ((delta% proposal) 1 11 157 3)) ?_
  decide +kernel

private theorem part6 : Window 1 11 160 4 210596 := by
  refine verified (eval% ((delta% proposal) 1 11 160 4)) ?_
  decide +kernel

private theorem part7 : Window 1 11 164 4 196989 := by
  refine verified (eval% ((delta% proposal) 1 11 164 4)) ?_
  decide +kernel

private theorem part8 : Window 1 11 168 4 195533 := by
  refine verified (eval% ((delta% proposal) 1 11 168 4)) ?_
  decide +kernel

private theorem part9 : Window 1 11 172 4 196117 := by
  refine verified (eval% ((delta% proposal) 1 11 172 4)) ?_
  decide +kernel

private theorem part10 : Window 1 11 176 4 193830 := by
  refine verified (eval% ((delta% proposal) 1 11 176 4)) ?_
  decide +kernel

private theorem part11 : Window 1 11 180 1 48871 := by
  refine verified (eval% ((delta% proposal) 1 11 180 1)) ?_
  decide +kernel

theorem interval_1_11_145 : Window 1 11 145 36 1870000 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join part11)
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
