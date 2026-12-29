module

public import RFT31NineReaderDefinitions
public import RFT31OrbitStatement
import RFT31TriCoverage
import RFT31TriScreen
import RFT31CyclicDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace CyclicFibre

theorem raw_screen (i : Index) (hi : 32 ≤ i.val) : orbitScreen (key i) :=
  fun b _ _ hξ hω => traced_screen (all_keys i hi b) hξ hω

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
