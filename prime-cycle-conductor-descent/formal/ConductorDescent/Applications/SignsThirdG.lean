module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 19 to 21

Compare the 69,120 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered19 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6397567227903905000000*2^40) (6400000000000000000000*2^40)).2.2

theorem interval19 : Scan.Window (signs.third quarters).test
    (6397567227903905000000*2^40) (6400000000000000000000*2^40) 20480 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered19 ?_
  decide +kernel

private noncomputable def offered20 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6400000000000000000000*2^40) (6499024210360000000000*2^40)).2.2

theorem interval20 : Scan.Window (signs.third quarters).test
    (6400000000000000000000*2^40) (6499024210360000000000*2^40) 25600 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered20 ?_
  decide +kernel

private noncomputable def offered21 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6499024210360000000000*2^40) (6499024210380030000000*2^40)).2.2

theorem interval21 : Scan.Window (signs.third quarters).test
    (6499024210360000000000*2^40) (6499024210380030000000*2^40) 23040 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered21 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
