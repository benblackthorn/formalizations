module

public import ConductorDescent.Applications.ArcData

/-!
# Parity intervals 9 and 10

The comparisons read the proposed banks independently.
The two reports retain 243 records in total.
-/

public section

namespace ConductorDescent.Pentagon.Parity

theorem interval8 : Region 58343387304160 67070444244738 1340536 (report 8) :=
  checked (bank 8) (by decide +kernel)

theorem interval9 : Region 67070444244738 76965813944320 602148 (report 9) :=
  checked (bank 9) (by decide +kernel)

end ConductorDescent.Pentagon.Parity
