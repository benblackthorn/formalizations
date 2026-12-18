module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 4 to 6

Compare the 49,176 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered4 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5908728346144800000000*2^40) (5908728346235140000000*2^40)).2.2

theorem interval4 : Scan.Window (signs.third quarters).test
    (5908728346144800000000*2^40) (5908728346235140000000*2^40) 24120 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered4 ?_
  decide +kernel

private noncomputable def offered5 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5908728346235140000000*2^40) (5908728346235200000000*2^40)).2.2

theorem interval5 : Scan.Window (signs.third quarters).test
    (5908728346235140000000*2^40) (5908728346235200000000*2^40) 13824 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered5 ?_
  decide +kernel

private noncomputable def offered6 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5908728346235200000000*2^40) (5908728346592700000000*2^40)).2.2

theorem interval6 : Scan.Window (signs.third quarters).test
    (5908728346235200000000*2^40) (5908728346592700000000*2^40) 11232 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered6 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
