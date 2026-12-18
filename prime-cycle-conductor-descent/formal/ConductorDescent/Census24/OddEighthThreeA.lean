module

public import ConductorDescent.Census24.OddQuarterThree

/-!
# Eight columns at multiplier 3, intervals 1 to 3
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def eighthBank1 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    0 (1000000000000000000*2^32)).2.2

theorem eighth1 : Scan.Window (schedule.third quarters).test
    0 (1000000000000000000*2^32) 7552 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank1 ?_
  decide +kernel

private noncomputable def eighthBank2 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1000000000000000000*2^32) (1376152134610000000*2^32)).2.2

theorem eighth2 : Scan.Window (schedule.third quarters).test
    (1000000000000000000*2^32) (1376152134610000000*2^32) 6208 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank2 ?_
  decide +kernel

private noncomputable def eighthBank3 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152134610000000*2^32) (1376152134700000000*2^32)).2.2

theorem eighth3 : Scan.Window (schedule.third quarters).test
    (1376152134610000000*2^32) (1376152134700000000*2^32) 7776 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank3 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
