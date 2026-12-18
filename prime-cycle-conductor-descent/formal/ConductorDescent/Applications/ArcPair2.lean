module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 3 and 4

The comparisons read the proposed banks independently.
The two reports retain 327 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval2 : Region 3298569158914 8804750263044 1934844 (report 2) :=
  checked (bank 2) (by decide +kernel)

theorem interval3 : Region 8804750263044 20964041474558 1220684 (report 3) :=
  checked (bank 3) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
