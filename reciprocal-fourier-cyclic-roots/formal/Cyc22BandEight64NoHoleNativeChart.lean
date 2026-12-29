module

public import Cyc22BandEight64NoHoleNativeTransport

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

open scoped BigOperators
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (fork)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

variable {U V : Shore} {a : Fin 2}

namespace Orders

theorem long_injective (L : Orders U V a) :
    Function.Injective (fun i : Fin 6 => L.x (i.castAdd 2)) := by
  intro i j eq
  change L.x (i.castAdd 2) = L.x (j.castAdd 2) at eq
  have hr : keyResidue (L.rows (i.castAdd 2)).val = keyResidue (L.rows (j.castAdd 2)).val := by
    rw [L.physical_row (i.castAdd 2),L.physical_row (j.castAdd 2),eq]
  unfold rows at hr
  rw [joined_left,joined_left,onLayer_residue,onLayer_residue] at hr
  exact L.X.injective (Subtype.ext hr)

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
