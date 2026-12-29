module

import Cyc22DigitsLabel
public import Cyc22BandEight64NoHoleNativeCoordinates

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

open scoped BigOperators
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (fork)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

namespace Orders

variable {U V : Shore} {a : Fin 2}

/-- Signed row and odd-only row use the identical wave at q^12.
The two last rows have the actual opposite parity. -/
@[expose] def signed (L : Orders U V a) (q : C22ProjectiveRoot) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => (if i.val < 6 then 1 else bit (parity (L.cols j).val)) *
    phase q (L.x i * L.w j)

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
