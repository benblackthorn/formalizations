module

public import ConductorDescent.Census24.OddParentsThree

/-!
# Four columns at multiplier 3, intervals 7 to 9
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def quarterBank7 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (1000000000*2^32) (1100000000*2^32)).2.2

theorem quarter7 : Scan.Window (schedule.second rows).test
    (1000000000*2^32) (1100000000*2^32) 8382 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank7 ?_
  decide +kernel

private noncomputable def quarterBank8 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (1100000000*2^32) (1600000000*2^32)).2.2

theorem quarter8 : Scan.Window (schedule.second rows).test
    (1100000000*2^32) (1600000000*2^32) 7574 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank8 ?_
  decide +kernel

private noncomputable def quarterBank9 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (1600000000*2^32) (2^64)).2.2

theorem quarter9 : Scan.Window (schedule.second rows).test
    (1600000000*2^32) (2^64) 8262 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank9 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
