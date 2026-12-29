module

public import Cyc22BandEightConstantPositiveCount
public import Cyc22ZeroRepeatPositiveConstantRows

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantMasks

open Legendre.Kary.Signed.Laurent.FourierNewton

attribute [local irreducible] ConstantRows.rows ConstantColumns.columns

/-- Equality on original labelled masks in the ordered constant-column branch
of width eight, at the very same q; no reverse inclusion is supplied. -/
theorem constantPositive_eq_original (q : C22ProjectiveRoot) :
    constantPositive q = original := by
  apply constantPositive_eq_original_of_rows q
  intro U V pos u6 v5 noRepeat hV
  exact ConstantRows.positive_zero_repeat_constant_rows q pos u6 v5 noRepeat hV

/-- Count only this constant-column branch, not the entire (6,5) sector. -/
theorem labelled_constantPositive (q : C22ProjectiveRoot) :
    (constantPositive q).card = 242000 ∧
      ((constantPositive q).filter fun T => doubles T.1 = 1 ∧ doubles T.2 = 0).card = 96800 ∧
      ((constantPositive q).filter fun T => doubles T.1 = 2 ∧ doubles T.2 = 0).card = 145200 := by
  rw [constantPositive_eq_original q]
  exact labelled_masks

end ConstantMasks
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
