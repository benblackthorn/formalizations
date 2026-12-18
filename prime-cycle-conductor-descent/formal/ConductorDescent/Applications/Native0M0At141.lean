module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 141 through 180

The first moment is (0, 0). Check 1,157,428 representatives
in 10 separate comparisons for a total weight of 1,978,700.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 0 0 141 4 196288 := by
  refine verified (eval% ((delta% proposal) 0 0 141 4)) ?_
  decide +kernel

private theorem part2 : Window 0 0 145 4 199264 := by
  refine verified (eval% ((delta% proposal) 0 0 145 4)) ?_
  decide +kernel

private theorem part3 : Window 0 0 149 4 195952 := by
  refine verified (eval% ((delta% proposal) 0 0 149 4)) ?_
  decide +kernel

private theorem part4 : Window 0 0 153 4 199264 := by
  refine verified (eval% ((delta% proposal) 0 0 153 4)) ?_
  decide +kernel

private theorem part5 : Window 0 0 157 4 197816 := by
  refine verified (eval% ((delta% proposal) 0 0 157 4)) ?_
  decide +kernel

private theorem part6 : Window 0 0 161 4 197344 := by
  refine verified (eval% ((delta% proposal) 0 0 161 4)) ?_
  decide +kernel

private theorem part7 : Window 0 0 165 4 197344 := by
  refine verified (eval% ((delta% proposal) 0 0 165 4)) ?_
  decide +kernel

private theorem part8 : Window 0 0 169 4 198260 := by
  refine verified (eval% ((delta% proposal) 0 0 169 4)) ?_
  decide +kernel

private theorem part9 : Window 0 0 173 4 198788 := by
  refine verified (eval% ((delta% proposal) 0 0 173 4)) ?_
  decide +kernel

private theorem part10 : Window 0 0 177 4 198380 := by
  refine verified (eval% ((delta% proposal) 0 0 177 4)) ?_
  decide +kernel

theorem interval_0_0_141 : Window 0 0 141 40 1978700 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join part10
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
