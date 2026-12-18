module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 5 and 6

The comparisons read the proposed banks independently.
The two reports retain 281 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval4 : Region 20964041474558 32110732836815 3595120 (report 4) :=
  checked (bank 4) (by decide +kernel)

theorem interval5 : Region 32110732836815 37383695193053 1109110 (report 5) :=
  checked (bank 5) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
