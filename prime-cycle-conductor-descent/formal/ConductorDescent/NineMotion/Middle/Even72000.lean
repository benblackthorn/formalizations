module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Blank

/-!
# The zero key from record 72000 through 77694
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

theorem zero72000 : interval Listed 1806342886040 4398046511104 := by
  refine included _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% window) (delta% cache) 72000 5695))) ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Certificates
