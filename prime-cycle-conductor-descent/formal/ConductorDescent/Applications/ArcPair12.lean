module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 13 and 14

The comparisons read the proposed banks independently.
The two reports retain 246 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval12 : Region 112150186033152 115448720916480 255428 (report 12) :=
  checked (bank 12) (by decide +kernel)

theorem interval13 : Region 115448720916480 158329674399744 232996 (report 13) :=
  checked (bank 13) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
