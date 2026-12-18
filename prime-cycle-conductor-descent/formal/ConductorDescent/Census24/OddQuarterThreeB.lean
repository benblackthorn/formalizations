module

public import ConductorDescent.Census24.OddParentsThree

/-!
# Four columns at multiplier 3, intervals 4 to 6
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity.GridThree

open Check

private noncomputable def quarterBank4 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (120000000*2^32) (200000000*2^32)).2.2

theorem quarter4 : Scan.Window (schedule.second rows).test
    (120000000*2^32) (200000000*2^32) 5900 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank4 ?_
  decide +kernel

private noncomputable def quarterBank5 : Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (200000000*2^32) (300000000*2^32)).2.2

theorem quarter5 : Scan.Window (schedule.second rows).test
    (200000000*2^32) (300000000*2^32) 4106 [] := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank5 ?_
  decide +kernel

/-- Proposed refinements and retained positions in interval 6. -/
@[expose]
noncomputable def quarterBank6 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 3 2 241 64 24 8 32 true (delta% rows)
    (300000000*2^32) (1000000000*2^32))

theorem quarter6 : Scan.Window (schedule.second rows).test
    (300000000*2^32) (1000000000*2^32) 7120 quarterBank6.2.1 := by
  have h : (schedule.second rows).Basis := by constructor <;> decide +kernel
  refine Check.checked h (by decide +kernel) quarterBank6.2.2 ?_
  decide +kernel

end Parity.GridThree

end ConductorDescent.Census24.OddLabels
