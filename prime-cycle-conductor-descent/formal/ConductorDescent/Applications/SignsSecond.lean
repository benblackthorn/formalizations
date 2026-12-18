module

import ConductorDescent.Applications.SignsSecondA
import ConductorDescent.Applications.SignsSecondB
public import ConductorDescent.Applications.SignsSecondC

/-!
# The signed comparison at four columns

Seven consecutive intervals compare all the refinements
of the retained two-column records. The new report has 442
entries.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Check

/-- The four-column records to be tested at resolution eight. -/
@[expose]
noncomputable def quarters : List ℕ :=
  eval% ((delta% proposal) 2 2 521 235 5 10 40 true (delta% pairs) 0 (2^80)).2.1

theorem second : Scan.Window (signs.second pairs).test 0 (2^80) 29536 quarters := by
  have h := section6.join section7 (by decide) (by decide)
  have h := section5.join h (by decide) (by decide)
  have h := section4.join h (by decide) (by decide)
  have h := section3.join h (by decide) (by decide)
  have h := section2.join h (by decide) (by decide)
  have h := section1.join h (by decide) (by decide)
  have e : bank1.2.1 ++ bank2.2.1 ++ bank3.2.1 ++ bank4.2.1 ++
      bank5.2.1 ++ bank6.2.1 ++ bank7.2.1 = quarters := by decide +kernel
  rw [← e]
  simpa only [List.append_assoc] using h

end ConductorDescent.Pentagon.Signs
