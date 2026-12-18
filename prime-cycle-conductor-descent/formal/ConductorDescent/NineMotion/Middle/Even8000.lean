module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Blank

/-!
# The zero key from record 8000 through 15999
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

theorem zero8000 : interval Listed 645371920384 705635651584 := by
  refine included _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% window) (delta% cache) 8000 8000))) ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Certificates
