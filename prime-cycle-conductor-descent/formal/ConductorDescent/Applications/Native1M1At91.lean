module

public import ConductorDescent.Applications.NativeProposal

/-!
# Quadratic addresses 91 through 138

The first moment is (1, 1). Check 1,363,837 representatives
in 12 separate comparisons for a total weight of 2,329,933.
-/

public section

namespace ConductorDescent.Nineteen.Columns

private theorem part1 : Window 1 1 91 4 211568 := by
  refine verified (eval% ((delta% proposal) 1 1 91 4)) ?_
  decide +kernel

private theorem part2 : Window 1 1 95 4 208160 := by
  refine verified (eval% ((delta% proposal) 1 1 95 4)) ?_
  decide +kernel

private theorem part3 : Window 1 1 99 4 211362 := by
  refine verified (eval% ((delta% proposal) 1 1 99 4)) ?_
  decide +kernel

private theorem part4 : Window 1 1 103 4 195222 := by
  refine verified (eval% ((delta% proposal) 1 1 103 4)) ?_
  decide +kernel

private theorem part5 : Window 1 1 107 4 181186 := by
  refine verified (eval% ((delta% proposal) 1 1 107 4)) ?_
  decide +kernel

private theorem part6 : Window 1 1 111 4 183860 := by
  refine verified (eval% ((delta% proposal) 1 1 111 4)) ?_
  decide +kernel

private theorem part7 : Window 1 1 115 4 179959 := by
  refine verified (eval% ((delta% proposal) 1 1 115 4)) ?_
  decide +kernel

private theorem part8 : Window 1 1 119 4 180457 := by
  refine verified (eval% ((delta% proposal) 1 1 119 4)) ?_
  decide +kernel

private theorem part9 : Window 1 1 123 4 193090 := by
  refine verified (eval% ((delta% proposal) 1 1 123 4)) ?_
  decide +kernel

private theorem part10 : Window 1 1 127 4 196996 := by
  refine verified (eval% ((delta% proposal) 1 1 127 4)) ?_
  decide +kernel

private theorem part11 : Window 1 1 131 4 196242 := by
  refine verified (eval% ((delta% proposal) 1 1 131 4)) ?_
  decide +kernel

private theorem part12 : Window 1 1 135 4 191831 := by
  refine verified (eval% ((delta% proposal) 1 1 135 4)) ?_
  decide +kernel

theorem interval_1_1_91 : Window 1 1 91 48 2329933 := by
  have h1 := part1.join (part2.join (part3.join part4))
  have h2 := part5.join (part6.join (part7.join part8))
  have h3 := part9.join (part10.join (part11.join part12))
  exact h1.join (h2.join h3)

end ConductorDescent.Nineteen.Columns
