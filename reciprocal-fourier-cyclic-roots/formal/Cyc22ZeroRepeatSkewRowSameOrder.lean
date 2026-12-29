module

import Cyc22ZeroRepeatPositiveNonconstantCubic
public import Cyc22BandEightZeroRepeatMatrix
public import Cyc22ZeroRepeatSkewGradesForceRow
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open RF.CyclicRootRoles.At22.ZeroRepeat renaming listing_card → frame_card

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open BandEight.ZeroRepeat (omittedCols)
open RF.CyclicRootRoles.At22.ZeroRepeat

/-- The grade-two and cubic conclusions are pulled from the same original
ordered coefficient vanishing, not from two separately existential frames.
The five scalar readbacks are the remaining column-normalization inputs. -/
theorem skew_rows_of_one_ordered_exp_frame
    (C N Z : Finset K) (hC : C.card = 5) (sep : Disjoint C N)
    (Zorder : Fin 5 ≃ ↥Z) (Horder : Fin 3 ≃ ↥(omittedCols C N)) (n : Fin 3 ≃ ↥N)
    (t : Fin 3) (m y u v : K) (hm : m ≠ 0) (hy : y ≠ 0)
    (affine : ∀ x ∈ N,keyRootValue C x = u*(x-originalColumnMean C)+v)
    (hu : u = m^4*skewSlope t) (hv : v = m^5*skewIntercept t)
    (hs : ((n 0).val-originalColumnMean C)+((n 1).val-originalColumnMean C)+
      ((n 2).val-originalColumnMean C) = m*skewS t)
    (hp : ((n 0).val-originalColumnMean C)*((n 1).val-originalColumnMean C)+
      ((n 0).val-originalColumnMean C)*((n 2).val-originalColumnMean C)+
      ((n 1).val-originalColumnMean C)*((n 2).val-originalColumnMean C) = m^2*skewP t)
    (hq : complementP2 C = m^2*skewQ2 t)
    (zero :
      let o := omittedCenter Z
      ∀ d < 16, (expPairedMainAfter (fun i => (Zorder i).val) (fun i => (Horder i).val)
        (fun i => (n i).val) (o+y) (o-y)).coeff d = 0) :
    Z = standardSkewRow.image (fun x => omittedCenter Z+(y/skewHalfGap t)*x) := by
  have ab2 := nonconstant_ordered_grade13 C N Z hC sep Zorder Horder n y u v hy affine
    ⟨zero 11 (by decide),zero 13 (by decide)⟩
  have ab3 := nonconstant_ordered_grade14 C N Z hC sep Zorder Horder n y u v hy affine
    ⟨zero 11 (by decide),zero 13 (by decide),zero 14 (by decide)⟩
  apply skew_grades_force_row_shape ⟨Zorder⟩ (frame_card Zorder) t m y u v _ _
    (complementP2 C) hm hy hu hv hs hp hq
  · simpa only [Fin.sum_univ_three] using ab2
  · exact ab3

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
