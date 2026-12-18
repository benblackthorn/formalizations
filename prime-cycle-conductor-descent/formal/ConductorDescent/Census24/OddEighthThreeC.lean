module

public import ConductorDescent.Census24.OddQuarterThree

/-!
# Eight columns at multiplier 3, intervals 7 to 8
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def eighthBank7 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152137100000000*2^32) (1376152137200000000*2^32)).2.2

theorem eighth7 : Scan.Window (schedule.third quarters).test
    (1376152137100000000*2^32) (1376152137200000000*2^32) 7776 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank7 ?_
  decide +kernel

private noncomputable def eighthBank8 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152137200000000*2^32) (1376152137210000000*2^32)).2.2

theorem eighth8 : Scan.Window (schedule.third quarters).test
    (1376152137200000000*2^32) (1376152137210000000*2^32) 5504 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank8 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
