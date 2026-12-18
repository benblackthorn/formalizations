module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 16 to 18

Compare the 71,872 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered16 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6080514116502900000000*2^40) (6100000000000000000000*2^40)).2.2

theorem interval16 : Scan.Window (signs.third quarters).test
    (6080514116502900000000*2^40) (6100000000000000000000*2^40) 23872 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered16 ?_
  decide +kernel

private noncomputable def offered17 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6100000000000000000000*2^40) (6383732157123900000000*2^40)).2.2

theorem interval17 : Scan.Window (signs.third quarters).test
    (6100000000000000000000*2^40) (6383732157123900000000*2^40) 24768 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered17 ?_
  decide +kernel

private noncomputable def offered18 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (6383732157123900000000*2^40) (6397567227903905000000*2^40)).2.2

theorem interval18 : Scan.Window (signs.third quarters).test
    (6383732157123900000000*2^40) (6397567227903905000000*2^40) 23232 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered18 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
