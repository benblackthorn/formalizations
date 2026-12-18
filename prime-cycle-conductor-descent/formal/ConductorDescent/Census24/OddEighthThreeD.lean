module

public import ConductorDescent.Census24.OddQuarterThree

/-!
# Eight columns at multiplier 3, intervals 9 to 10
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def eighthBank9 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1376152137210000000*2^32) (1400000000000000000*2^32)).2.2

theorem eighth9 : Scan.Window (schedule.third quarters).test
    (1376152137210000000*2^32) (1400000000000000000*2^32) 3888 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank9 ?_
  decide +kernel

private noncomputable def eighthBank10 : Offer :=
  eval% ((delta% proposal) 3 4 241 8 24 8 64 true (delta% quarters)
    (1400000000000000000*2^32) (2^96)).2.2

theorem eighth10 : Scan.Window (schedule.third quarters).test
    (1400000000000000000*2^32) (2^96) 8368 [] := by
  have h : (schedule.third quarters).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) eighthBank10 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
