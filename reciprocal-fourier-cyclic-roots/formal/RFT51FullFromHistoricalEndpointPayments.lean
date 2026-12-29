module

public import Cyc22SignedHistoricalEndpointReadback

import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace RF.CyclicRootRoles.T51.NativeSignedReceiver

open Cyc22.LengthInterface (Coverage SignedLedger)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

/-- The primitive root is literally the one in the printed balanced
arrangement, not an independently selected root or a relabelled count. -/
@[expose] noncomputable def sourceRoot : C22ProjectiveRoot :=
  ⟨At22.zeta, by simpa [At22.zeta] using Complex.isPrimitiveRoot_exp 22 (by decide)⟩

end RF.CyclicRootRoles.T51.NativeSignedReceiver
