module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Blank

/-!
# The zero key from record 48000 through 55999
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

theorem zero48000 : interval Listed 1249083208896 1256721036498 := by
  refine included _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% window) (delta% cache) 48000 8000))) ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Certificates
