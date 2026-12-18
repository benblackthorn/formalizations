module

public import ConductorDescent.Applications.SignsFirst

/-!
# Four signed time columns, intervals 3 to 5

The two-column histories select 15,104 refinements.
Check their signed keys and carry every possible match
into the eight-column comparison.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

/-- Proposed refinements in interval 3. -/
@[expose]
noncomputable def bank3 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    (5420000000*2^40) (5520000000*2^40))

theorem section3 : Scan.Window (signs.second pairs).test
    (5420000000*2^40) (5520000000*2^40) 5152 bank3.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank3.2.2 ?_
  decide +kernel

/-- Proposed refinements in interval 4. -/
@[expose]
noncomputable def bank4 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    (5520000000*2^40) (5810000000*2^40))

theorem section4 : Scan.Window (signs.second pairs).test
    (5520000000*2^40) (5810000000*2^40) 5552 bank4.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank4.2.2 ?_
  decide +kernel

/-- Proposed refinements in interval 5. -/
@[expose]
noncomputable def bank5 : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs)
    (5810000000*2^40) (10000000000*2^40))

theorem section5 : Scan.Window (signs.second pairs).test
    (5810000000*2^40) (10000000000*2^40) 4400 bank5.2.1 := by
  have h : (signs.second pairs).Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) bank5.2.2 ?_
  decide +kernel

end ConductorDescent.Pentagon.Signs
