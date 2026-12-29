module

public import Cyc22PaleyBandSixUpperRimPhysical

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

attribute [local irreducible] evenPairs Skew.family Residues.family

open Tied

end Rim

/-- This is the exact six field of FiveBands, not a signed Euler sum
over the other widths. The root is the same as in band_weighted. -/
theorem width_six (q : C22ProjectiveRoot) : bandTotal 6 = 1456840 :=
  (Balanced.exact_iff q).mpr (Rim.no_residual q)

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
