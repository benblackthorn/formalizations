module

public import ConductorDescent.Census24.OddParentsSeven

/-!
# Four columns at multiplier 7, intervals 1 to 2
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridSeven

open Check

private noncomputable def quarterBank1 : Offer :=
  eval% ((delta% proposal) 7 2 281 228 4 9 36 true (delta% rows)
    0 (2000000000*2^36)).2.2

theorem quarter1 : Scan.Window (schedule.second rows).test
    0 (2000000000*2^36) 6636 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank1 ?_
  decide +kernel

private noncomputable def quarterBank2 : Offer :=
  eval% ((delta% proposal) 7 2 281 228 4 9 36 true (delta% rows)
    (2000000000*2^36) (2^72)).2.2

theorem quarter2 : Scan.Window (schedule.second rows).test
    (2000000000*2^36) (2^72) 6384 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank2 ?_
  decide +kernel

end Parity.GridSeven

end ConductorDescent.Census24.OddLabels
