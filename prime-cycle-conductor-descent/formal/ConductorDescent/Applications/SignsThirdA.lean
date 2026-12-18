module

public import ConductorDescent.Applications.SignsSecond

/-!
# Eight signed time columns, intervals 1 to 3

Compare the 64,912 refinements selected by these
four-column keys. No mixed match remains.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

private noncomputable def offered1 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    0 (5908728346123300000000*2^40)).2.2

theorem interval1 : Scan.Window (signs.third quarters).test
    0 (5908728346123300000000*2^40) 5568 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered1 ?_
  decide +kernel

private noncomputable def offered2 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5908728346123300000000*2^40) (5908728346123310000000*2^40)).2.2

theorem interval2 : Scan.Window (signs.third quarters).test
    (5908728346123300000000*2^40) (5908728346123310000000*2^40) 35136 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered2 ?_
  decide +kernel

private noncomputable def offered3 : Offer :=
  eval% ((delta% proposal) 2 4 521 315 5 10 80 true (delta% quarters)
    (5908728346123310000000*2^40) (5908728346144800000000*2^40)).2.2

theorem interval3 : Scan.Window (signs.third quarters).test
    (5908728346123310000000*2^40) (5908728346144800000000*2^40) 24208 [] := by
  have h : (signs.third quarters).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) offered3 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
