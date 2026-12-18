module

public import ConductorDescent.Applications.SignsFirst

/-!
# Four signed time columns, intervals 6 to 7

The two-column histories select 10,722 refinements.
Check their signed keys and carry every possible match
into the eight-column comparison.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

/-- Proposed refinements in interval 6. -/
@[expose]
noncomputable def bank6 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    (10000000000*2^40) (26900000000*2^40))

theorem section6 : Scan.Window (signs.second pairs).test
    (10000000000*2^40) (26900000000*2^40) 3786 bank6.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank6.2.2 ?_
  decide +kernel

/-- Proposed refinements in interval 7. -/
@[expose]
noncomputable def bank7 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    (26900000000*2^40) (2^80))

theorem section7 : Scan.Window (signs.second pairs).test
    (26900000000*2^40) (2^80) 6936 bank7.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank7.2.2 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
