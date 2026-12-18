module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 7 and 8

The comparisons read the proposed banks independently.
The two reports retain 318 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval6 : Region 37383695193053 39788396532222 1388108 (report 6) :=
  checked (bank 6) (by decide +kernel)

theorem interval7 : Region 39788396532222 58343387304160 3123212 (report 7) :=
  checked (bank 7) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
