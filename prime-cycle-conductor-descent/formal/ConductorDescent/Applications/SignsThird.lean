module

import ConductorDescent.Applications.SignsThirdA
import ConductorDescent.Applications.SignsThirdB
import ConductorDescent.Applications.SignsThirdC
import ConductorDescent.Applications.SignsThirdD
import ConductorDescent.Applications.SignsThirdE
import ConductorDescent.Applications.SignsThirdF
import ConductorDescent.Applications.SignsThirdG
public import ConductorDescent.Applications.SignsThirdH

/-!
# Empty final report for signed pentagons

The last twenty-four intervals contain 524,812 rows.
No pair with a nonplain parent survives the comparison.
-/

public section

namespace ConductorDescent.Pentagon.Signs

theorem third : Scan.Window (signs.third quarters).test 0 (2^120) 524812 [] := by
  have h := interval23.join interval24 (by decide) (by decide)
  have h := interval22.join h (by decide) (by decide)
  have h := interval21.join h (by decide) (by decide)
  have h := interval20.join h (by decide) (by decide)
  have h := interval19.join h (by decide) (by decide)
  have h := interval18.join h (by decide) (by decide)
  have h := interval17.join h (by decide) (by decide)
  have h := interval16.join h (by decide) (by decide)
  have h := interval15.join h (by decide) (by decide)
  have h := interval14.join h (by decide) (by decide)
  have h := interval13.join h (by decide) (by decide)
  have h := interval12.join h (by decide) (by decide)
  have h := interval11.join h (by decide) (by decide)
  have h := interval10.join h (by decide) (by decide)
  have h := interval9.join h (by decide) (by decide)
  have h := interval8.join h (by decide) (by decide)
  have h := interval7.join h (by decide) (by decide)
  have h := interval6.join h (by decide) (by decide)
  have h := interval5.join h (by decide) (by decide)
  have h := interval4.join h (by decide) (by decide)
  have h := interval3.join h (by decide) (by decide)
  have h := interval2.join h (by decide) (by decide)
  have h := interval1.join h (by decide) (by decide)
  exact h

end ConductorDescent.Pentagon.Signs
