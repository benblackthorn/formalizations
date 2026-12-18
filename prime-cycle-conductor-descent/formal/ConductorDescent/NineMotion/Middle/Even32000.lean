module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Blank

/-!
# The zero key from record 32000 through 39999
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

theorem zero32000 : interval Listed 1179141345280 1188924560531 := by
  refine included _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% window) (delta% cache) 32000 8000))) ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Certificates
