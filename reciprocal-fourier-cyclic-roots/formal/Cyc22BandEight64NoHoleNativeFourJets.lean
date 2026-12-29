module

public import Cyc22BandEight64NoHoleInverseBlocks
public import Cyc22BandEight64NoHoleNativeChart

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Orders

variable {U V : Shore} {a : Fin 2}

theorem short_injective (L : Orders U V a) : Function.Injective (lastTwo L.x) := by
  have e0 : lastTwo L.x 0 = 1 := L.dyad.1
  have e1 : lastTwo L.x 1 = -1 := L.dyad.2
  have ne : lastTwo L.x 0 ≠ lastTwo L.x 1 := by
    rw [e0,e1]
    decide
  intro i j eq
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ne eq).elim
  · exact (ne eq.symm).elim
  · rfl

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
