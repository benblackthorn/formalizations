module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 22 to 24

Compare the 57,988 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered22 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6499024210380030000000*2^40) (10000000000000000000000*2^40)).2.2

theorem interval22 : Scan.Window (signs.third quarters).test
    (6499024210380030000000*2^40) (10000000000000000000000*2^40) 27136 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered22 ?_
  decide +kernel

private noncomputable def offered23 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (10000000000000000000000*2^40) (29515971588085700000000*2^40)).2.2

theorem interval23 : Scan.Window (signs.third quarters).test
    (10000000000000000000000*2^40) (29515971588085700000000*2^40) 21136 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered23 ?_
  decide +kernel

private noncomputable def offered24 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (29515971588085700000000*2^40) (2^120)).2.2

theorem interval24 : Scan.Window (signs.third quarters).test
    (29515971588085700000000*2^40) (2^120) 9716 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered24 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
