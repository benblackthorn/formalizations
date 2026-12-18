module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 10 to 12

Compare the 76,864 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered10 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5954845250399860000000*2^40) (5954845250757670000000*2^40)).2.2

theorem interval10 : Scan.Window (signs.third quarters).test
    (5954845250399860000000*2^40) (5954845250757670000000*2^40) 23616 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered10 ?_
  decide +kernel

private noncomputable def offered11 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5954845250757670000000*2^40) (5965222062799410000000*2^40)).2.2

theorem interval11 : Scan.Window (signs.third quarters).test
    (5954845250757670000000*2^40) (5965222062799410000000*2^40) 25344 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered11 ?_
  decide +kernel

private noncomputable def offered12 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5965222062799410000000*2^40) (5965222062820890000000*2^40)).2.2

theorem interval12 : Scan.Window (signs.third quarters).test
    (5965222062799410000000*2^40) (5965222062820890000000*2^40) 27904 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered12 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
