module

public import ConductorDescent.Applications.ArcReports
import ConductorDescent.Applications.ArcPair0
import ConductorDescent.Applications.ArcPair2
import ConductorDescent.Applications.ArcPair4
import ConductorDescent.Applications.ArcPair6
import ConductorDescent.Applications.ArcPair8
import ConductorDescent.Applications.ArcPair10
import ConductorDescent.Applications.ArcPair12

/-!
# The complete parity comparison

The fourteen disjoint windows have total mass 17,840,040.
This is the mass of all admissible records. Every matched
pair therefore has representatives among the 2,064
reported records.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem parity : Survives reports.flatten := by
  have h := interval12.join interval13 (by decide) (by decide)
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
  have h := interval0.join h (by decide) (by decide)
  have he :
      report 0 ++ report 1 ++ report 2 ++ report 3 ++ report 4 ++ report 5 ++ report 6 ++
      report 7 ++ report 8 ++ report 9 ++ report 10 ++ report 11 ++ report 12 ++
      report 13 = reports.flatten := by decide +kernel
  rw [← he]
  simpa only [List.append_assoc] using Region.complete h

end ConductorDescent.Pentagon.Parity
