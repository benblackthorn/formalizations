module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 7 to 9

Compare the 63,136 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered7 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5908728346592700000000*2^40) (5910000000000000000000*2^40)).2.2

theorem interval7 : Scan.Window (signs.third quarters).test
    (5908728346592700000000*2^40) (5910000000000000000000*2^40) 23040 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered7 ?_
  decide +kernel

private noncomputable def offered8 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5910000000000000000000*2^40) (5954845250309520000000*2^40)).2.2

theorem interval8 : Scan.Window (signs.third quarters).test
    (5910000000000000000000*2^40) (5954845250309520000000*2^40) 19936 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered8 ?_
  decide +kernel

private noncomputable def offered9 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5954845250309520000000*2^40) (5954845250399860000000*2^40)).2.2

theorem interval9 : Scan.Window (signs.third quarters).test
    (5954845250309520000000*2^40) (5954845250399860000000*2^40) 20160 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered9 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
