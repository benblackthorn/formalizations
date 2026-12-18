module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 1 and 2

The comparisons read the proposed banks independently.
The two reports retain 325 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval0 : Region 0 1163933078256 484850 (report 0) :=
  checked (bank 0) (by decide +kernel)

theorem interval1 : Region 1163933078256 3298569158914 994080 (report 1) :=
  checked (bank 1) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
