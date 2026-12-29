module

public import Cyc22PrimeInterpolation

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

/-- Residues in the first four positions of the column tuple. -/
@[expose] def evenSet (t : Fin 8 → F₁₁) : Finset F₁₁ :=
  Finset.univ.image (fun i : Fin 4 => t (i.castAdd 4))

/-- Residues in the last four positions of the column tuple. -/
@[expose] def oddSet (t : Fin 8 → F₁₁) : Finset F₁₁ :=
  Finset.univ.image (fun i : Fin 4 => t (Fin.natAdd 4 i))

variable (t : Fin 8 → F₁₁) (inj : Function.Injective t)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
