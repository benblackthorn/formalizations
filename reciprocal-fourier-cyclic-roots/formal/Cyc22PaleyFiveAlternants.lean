module

public import Cyc22PaleyFiveMix

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Repeated triples are deliberately included in fiveSym with
multiplicity two, already incorporated in the integer coefficients. -/
theorem five_cube_seven : cubePatch (fun t => t^7) 0 =
    (fun x y z => 21 * fiveSym 1 1 5 x y z + 105 * fiveSym 1 2 4 x y z +
      70 * fiveSym 3 3 1 x y z + 105 * fiveSym 2 2 3 x y z) := by
  funext x y z
  unfold cubePatch fiveSym
  ring

theorem five_cube_eight : cubePatch (fun t => t^8) 0 =
    (fun x y z => 28 * fiveSym 1 1 6 x y z + 168 * fiveSym 1 2 5 x y z +
      280 * fiveSym 1 3 4 x y z + 210 * fiveSym 2 2 4 x y z +
      280 * fiveSym 3 3 2 x y z) := by
  funext x y z
  unfold cubePatch fiveSym
  ring

/-- Vandermonde product on zero and three selected residues. -/
@[expose] def fiveV (x y z : F) : F := x*y*z*(y-x)*(z-x)*(z-y)

/-- Second complete homogeneous symmetric function of three residues. -/
@[expose] def fiveH (x y z : F) : F := (x+y+z)^2 - threeE x y z

variable (x y z : F)

theorem five_124 : fiveAlt 1 2 4 x y z = fiveV x y z * (x+y+z) := by
  unfold fiveAlt fiveV
  ring

theorem five_125 : fiveAlt 1 2 5 x y z = fiveV x y z * fiveH x y z := by
  unfold fiveAlt fiveV fiveH threeE
  ring

theorem five_134 : fiveAlt 1 3 4 x y z = fiveV x y z * threeE x y z := by
  unfold fiveAlt fiveV threeE
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
