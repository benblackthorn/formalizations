module

public import ConductorDescent.Census24.OddQuarterThree

/-!
# Eight columns at multiplier 3, intervals 4 to 6
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def eighthBank4 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152134700000000*2^32) (1376152134800000000*2^32)).2.2

theorem eighth4 : Scan.Window (schedule.third quarters).test
    (1376152134700000000*2^32) (1376152134800000000*2^32) 5504 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank4 ?_
  decide +kernel

private noncomputable def eighthBank5 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152134800000000*2^32) (1376152135000000000*2^32)).2.2

theorem eighth5 : Scan.Window (schedule.third quarters).test
    (1376152134800000000*2^32) (1376152135000000000*2^32) 3888 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank5 ?_
  decide +kernel

private noncomputable def eighthBank6 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152135000000000*2^32) (1376152137100000000*2^32)).2.2

theorem eighth6 : Scan.Window (schedule.third quarters).test
    (1376152135000000000*2^32) (1376152137100000000*2^32) 6208 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank6 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
