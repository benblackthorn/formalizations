module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 11 and 12

The comparisons read the proposed banks independently.
The two reports retain 324 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval10 : Region 76965813944320 95657511616512 1121328 (report 10) :=
  checked (bank 10) (by decide +kernel)

theorem interval11 : Region 95657511616512 112150186033152 437596 (report 11) :=
  checked (bank 11) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
