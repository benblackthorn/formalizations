module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Blank

/-!
# The zero key from record 24000 through 31999
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

theorem zero24000 : interval Listed 766687883776 1179141345280 := by
  refine included _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% window) (delta% cache) 24000 8000))) ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Certificates
