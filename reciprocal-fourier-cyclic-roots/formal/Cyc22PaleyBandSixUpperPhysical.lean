module

import Cyc22IntegralDual
public import Cyc22PaleyBandSixUpperLiftFour
public import Cyc22PaleyBandSixUpperLiftFive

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

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- A fresh existence ingredient at both shapes; no assumed
choice of lattice scale or ordering of the sites is necessary. -/
theorem dual_pair (M L : Keys) : Nonempty (IntegralDual M × IntegralDual L) := by
  obtain ⟨u⟩ := integral_dual M
  obtain ⟨v⟩ := integral_dual L
  exact ⟨(u,v)⟩

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
