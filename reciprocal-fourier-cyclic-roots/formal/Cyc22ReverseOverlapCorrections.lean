module

public import Cyc22ReverseOverlapMixed

/-! Only columns two and three can contribute to the second correction. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

/-- The quadratic term after removing the leading power of each column. -/
@[expose] def bend (Z : Fin 4 → F) (p : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j =>
    if j = 2 then (-p / 12) * Z i ^ 4 else if j = 3 then (-p / 20) * Z i ^ 5 else 0

variable {E : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}

theorem Aligned.next_zero (a : Aligned E G) (Z : Fin 4 → F) (i j : Fin 4) :
    ((packet Z E * constantMatrix G) i j).coeff (1 + j.val) = 0 := by
  by_cases e : j = 3
  · subst j
    change ((packet Z E * constantMatrix G) i 3).coeff 4 = 0
    rw [mixed_coeff _ _ _ _ _ (by decide : 4 ≤ 5), a.four_three, mul_zero]
  · exact a.early Z i j (by omega) (by omega)

theorem Aligned.next_two (a : Aligned E G) (Z : Fin 4 → F) (i : Fin 4) :
    ((packet Z E * constantMatrix G) i 2).coeff 4 =
      (-(secondE (negative E)) / 12) * Z i ^ 4 := by
  rw [mixed_coeff _ _ _ _ _ (by decide : 4 ≤ 5), a.four_two,
    show ((4 : ℕ).factorial : F) = 24 by decide]
  calc
    _ = (2 / 24 : F) * (-(secondE (negative E))) * Z i ^ 4 := by ring
    _ = _ := by
      have he : (2 / 24 : F) = 1 / 12 :=
        (div_eq_div_iff (by decide) (by decide)).mpr (by decide)
      rw [he]
      ring

theorem Aligned.next_three (a : Aligned E G) (Z : Fin 4 → F) (i : Fin 4) :
    ((packet Z E * constantMatrix G) i 3).coeff 5 =
      (-(secondE (negative E)) / 20) * Z i ^ 5 := by
  rw [mixed_coeff _ _ _ _ _ (by decide : 5 ≤ 5), a.five_three,
    show ((5 : ℕ).factorial : F) = 120 by decide]
  calc
    _ = (6 / 120 : F) * (-(secondE (negative E))) * Z i ^ 5 := by ring
    _ = _ := by
      have he : (6 / 120 : F) = 1 / 20 :=
        (div_eq_div_iff (by decide) (by decide)).mpr (by decide)
      rw [he]
      ring

theorem Aligned.quadratic (a : Aligned E G) (Z : Fin 4 → F) (i j : Fin 4) :
    ((packet Z E * constantMatrix G) i j).coeff (2 + j.val) =
      bend Z (secondE (negative E)) i j := by
  fin_cases j
  · exact a.early Z i 0 (by decide : 2 < 4) (by decide)
  · exact a.early Z i 1 (by decide : 3 < 4) (by decide)
  · exact a.next_two Z i
  · exact a.next_three Z i

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
