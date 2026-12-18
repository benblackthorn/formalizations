module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 13 to 15

Compare the 71,744 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered13 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5965222062820890000000*2^40) (6000000000000000000000*2^40)).2.2

theorem interval13 : Scan.Window (signs.third quarters).test
    (5965222062820890000000*2^40) (6000000000000000000000*2^40) 27136 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered13 ?_
  decide +kernel

private noncomputable def offered14 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6000000000000000000000*2^40) (6066679045365000000000*2^40)).2.2

theorem interval14 : Scan.Window (signs.third quarters).test
    (6000000000000000000000*2^40) (6066679045365000000000*2^40) 26880 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered14 ?_
  decide +kernel

private noncomputable def offered15 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6066679045365000000000*2^40) (6080514116502900000000*2^40)).2.2

theorem interval15 : Scan.Window (signs.third quarters).test
    (6066679045365000000000*2^40) (6080514116502900000000*2^40) 17728 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered15 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
