module

public import Cyc22OneRepeatCircularActual

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open RF.CyclicRootRoles.At22.OneRepeatCircular

/-- Scope: the thirty normalized sites left by the separate raw-grade
screen. These checks do not verify the screen's completeness, and exact
determinant zero does not supply physical positivity. -/
@[expose] def shortlistTerms (z : Fin 5 → K) (h : K) (a : Fin 4 → K) : Terms :=
  detTerms 5 (circularBorder h 10 1 z a)

theorem normalized_row_1 :
    constantBuckets (shortlistTerms ![0, 1, 2, 9, 10] 0 ![2, 3, 8, 9]) := by
  decide +kernel

theorem normalized_row_2 :
    constantBuckets (shortlistTerms ![0, 1, 2, 9, 10] 0 ![2, 4, 7, 9]) := by
  decide +kernel

theorem normalized_row_3 :
    constantBuckets (shortlistTerms ![0, 1, 2, 9, 10] 0 ![2, 5, 6, 9]) := by
  decide +kernel

theorem normalized_row_4 :
    constantBuckets (shortlistTerms ![0, 1, 2, 9, 10] 0 ![3, 4, 7, 8]) := by
  decide +kernel

theorem normalized_row_5 :
    constantBuckets (shortlistTerms ![0, 1, 2, 9, 10] 0 ![3, 5, 6, 8]) := by
  decide +kernel

theorem normalized_row_6 :
    constantBuckets (shortlistTerms ![0, 1, 2, 9, 10] 0 ![4, 5, 6, 7]) := by
  decide +kernel

theorem normalized_row_7 :
    constantBuckets (shortlistTerms ![0, 1, 3, 8, 10] 0 ![2, 3, 8, 9]) := by
  decide +kernel

theorem normalized_row_8 :
    constantBuckets (shortlistTerms ![0, 1, 3, 8, 10] 0 ![2, 4, 7, 9]) := by
  decide +kernel

theorem normalized_row_9 :
    constantBuckets (shortlistTerms ![0, 1, 3, 8, 10] 0 ![2, 5, 6, 9]) := by
  decide +kernel

theorem normalized_row_10 :
    constantBuckets (shortlistTerms ![0, 1, 3, 8, 10] 0 ![3, 4, 7, 8]) := by
  decide +kernel

theorem normalized_row_11 :
    constantBuckets (shortlistTerms ![0, 1, 3, 8, 10] 0 ![3, 5, 6, 8]) := by
  decide +kernel

theorem normalized_row_12 :
    constantBuckets (shortlistTerms ![0, 1, 3, 8, 10] 0 ![4, 5, 6, 7]) := by
  decide +kernel

theorem normalized_row_13 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 0 ![2, 3, 8, 9]) := by
  decide +kernel

theorem normalized_row_14 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 0 ![2, 4, 7, 9]) := by
  decide +kernel

theorem normalized_row_15 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 0 ![2, 5, 6, 9]) := by
  decide +kernel

theorem normalized_row_16 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 0 ![3, 4, 7, 8]) := by
  decide +kernel

theorem normalized_row_17 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 0 ![3, 5, 6, 8]) := by
  decide +kernel

theorem normalized_row_18 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 0 ![4, 5, 6, 7]) := by
  decide +kernel

theorem normalized_row_19 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 4 ![2, 3, 5, 6]) := by
  decide +kernel

theorem normalized_row_20 :
    constantBuckets (shortlistTerms ![0, 1, 4, 7, 10] 7 ![5, 6, 8, 9]) := by
  decide +kernel

theorem normalized_row_21 :
    constantBuckets (shortlistTerms ![0, 1, 5, 6, 10] 0 ![2, 3, 8, 9]) := by
  decide +kernel

theorem normalized_row_22 :
    constantBuckets (shortlistTerms ![0, 1, 5, 6, 10] 0 ![2, 4, 7, 9]) := by
  decide +kernel

theorem normalized_row_23 :
    constantBuckets (shortlistTerms ![0, 1, 5, 6, 10] 0 ![2, 5, 6, 9]) := by
  decide +kernel

theorem normalized_row_24 :
    constantBuckets (shortlistTerms ![0, 1, 5, 6, 10] 0 ![3, 4, 7, 8]) := by
  decide +kernel

theorem normalized_row_25 :
    constantBuckets (shortlistTerms ![0, 1, 5, 6, 10] 0 ![3, 5, 6, 8]) := by
  decide +kernel

theorem normalized_row_26 :
    constantBuckets (shortlistTerms ![0, 1, 5, 6, 10] 0 ![4, 5, 6, 7]) := by
  decide +kernel

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
