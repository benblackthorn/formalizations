module

public import ConductorDescent.Applications.SignsFirst

/-!
# Four signed time columns, intervals 1 to 2

The two-column histories select 3,710 refinements.
Check their signed keys and carry every possible match
into the eight-column comparison.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

/-- Proposed refinements in interval 1. -/
@[expose]
noncomputable def bank1 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    0 (5400000000*2^40))

theorem section1 : Scan.Window (signs.second pairs).test
    0 (5400000000*2^40) 2378 bank1.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank1.2.2 ?_
  decide +kernel

/-- Proposed refinements in interval 2. -/
@[expose]
noncomputable def bank2 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    (5400000000*2^40) (5420000000*2^40))

theorem section2 : Scan.Window (signs.second pairs).test
    (5400000000*2^40) (5420000000*2^40) 1332 bank2.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank2.2.2 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
