module

public import Cyc22ReverseOverlapInsertion
public import Mathlib.Algebra.BigOperators.Fin

/-! The fourth and fifth powers at each of four arbitrary labelled roots. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- Sum of the roots. -/
@[expose] def firstE (Z : Fin 4 → F) : F := Z 0 + (Z 1 + (Z 2 + Z 3))

/-- Second elementary coefficient, with the monic quartic sign convention. -/
@[expose] def secondE (Z : Fin 4 → F) : F :=
  Z 0*Z 1 + Z 0*Z 2 + Z 1*Z 2 + (Z 0+Z 1+Z 2)*Z 3

/-- Sum of the four triple products. -/
@[expose] def thirdE (Z : Fin 4 → F) : F :=
  Z 0*Z 1*Z 2 + (Z 0*Z 1 + Z 0*Z 2 + Z 1*Z 2)*Z 3

/-- Constant coefficient of the monic quartic. -/
@[expose] def fourthE (Z : Fin 4 → F) : F := Z 0*Z 1*Z 2*Z 3

theorem firstE_sum (Z : Fin 4 → F) : firstE Z = ∑ i, Z i := by
  simp [Fin.sum_univ_succ, firstE]

theorem fourth_root (Z : Fin 4 → F) (i : Fin 4) :
    Z i ^ 4 =
      firstE Z * Z i ^ 3 - secondE Z * Z i ^ 2 + thirdE Z * Z i - fourthE Z := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp only [firstE, secondE, thirdE, fourthE] <;> ring

theorem fifth_root (Z : Fin 4 → F) (i : Fin 4) :
    Z i ^ 5 = (firstE Z ^ 2 - secondE Z) * Z i ^ 3 +
      (thirdE Z - firstE Z * secondE Z) * Z i ^ 2 +
      (firstE Z * thirdE Z - fourthE Z) * Z i - firstE Z * fourthE Z := by
  calc
    _ = (firstE Z * Z i ^ 3 - secondE Z * Z i ^ 2 +
        thirdE Z * Z i - fourthE Z) * Z i := by rw [← fourth_root]; ring
    _ = firstE Z * Z i ^ 4 - secondE Z * Z i ^ 3 +
        thirdE Z * Z i ^ 2 - fourthE Z * Z i := by ring
    _ = _ := by rw [fourth_root]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
