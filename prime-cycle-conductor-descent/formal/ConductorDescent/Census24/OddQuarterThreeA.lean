module

public import ConductorDescent.Census24.OddParentsThree

/-!
# Four columns at multiplier 3, intervals 1 to 3
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def quarterBank1 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    0 (100000000*2^32)).2.2

theorem quarter1 : Scan.Window (schedule.second rows).test
    0 (100000000*2^32) 5600 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank1 ?_
  decide +kernel

private noncomputable def quarterBank2 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (100000000*2^32) (110000000*2^32)).2.2

theorem quarter2 : Scan.Window (schedule.second rows).test
    (100000000*2^32) (110000000*2^32) 6900 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank2 ?_
  decide +kernel

/-- Proposed refinements and retained positions in interval 3. -/
@[expose]
noncomputable def quarterBank3 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (110000000*2^32) (120000000*2^32))

theorem quarter3 : Scan.Window (schedule.second rows).test
    (110000000*2^32) (120000000*2^32) 6482 quarterBank3.2.1 := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank3.2.2 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
