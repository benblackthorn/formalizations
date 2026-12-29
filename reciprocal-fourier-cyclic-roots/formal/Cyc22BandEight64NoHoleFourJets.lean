module

public import Cyc22BandEight64NoHoleMonicBlocks
public import Cyc22BandEight64NoHoleRowCoefficients

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

/-- Slot r in one block. The index h is relative to the divided
matrix. The degrees r+h reach 9 only on the long side. -/
@[expose] def dividedWave {n : ℕ} (x : Fin n → F₁₁) (r : Fin n) (t : F₁₁) (h : ℕ) :
    F₁₁ :=
  (r.val.factorial : F₁₁) * (remainder x (r.val+h) r * waveCoeff t (r.val+h))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
