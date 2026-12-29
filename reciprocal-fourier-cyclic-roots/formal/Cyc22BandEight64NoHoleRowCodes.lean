module

public import Cyc22BandEight64NoHoleNativeChart

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The minority pair is unordered. Its nonzero half-step has one
representative in the lower half of the eleven residues. -/
@[expose] def sectionSteps : Finset K := {1,2,3,4,5}

theorem section_steps : ∀ d : K, d ∈ sectionSteps ↔ d ≠ 0 ∧ d.val ≤ 5 := by decide

theorem section_sign : ∀ d : K, d ∈ sectionSteps → -d ∉ sectionSteps := by decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
