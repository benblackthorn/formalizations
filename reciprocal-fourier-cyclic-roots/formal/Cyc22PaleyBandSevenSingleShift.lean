module

public import Cyc22PaleySevenError
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

theorem reflected_nonzero {X : Keys} {y : F} (hy : y ∈ X) :
    0 ∉ reflectKeys y (Xᶜ) := by
  intro h
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
  have hxy : y = x := sub_eq_zero.mp he
  exact Finset.mem_compl.mp hx (hxy ▸ hy)

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
