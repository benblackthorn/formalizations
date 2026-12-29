module

import Cyc22IntegralExponent
public import Cyc22ReverseOverlapHigh
public import Mathlib.Algebra.Polynomial.Coeff

/-! Read the multiplier on one actual row to the necessary five powers only. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.IntegralJet
  renaming sum_coeff → coeff_total

/-- The same field matrix acts on every polynomial four-row determinant. -/
@[expose] noncomputable def constantMatrix (G : Matrix (Fin 4) (Fin 4) F) :
    Matrix (Fin 4) (Fin 4) F[X] := Matrix.of fun i j => C (G i j)

variable {E : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}

theorem mixed_coeff (Z E : Fin 4 → F) (G : Matrix (Fin 4) (Fin 4) F)
    (i j : Fin 4) {n : ℕ} (h : n ≤ 5) :
    ((packet Z E * constantMatrix G) i j).coeff n =
      (Z i ^ n / (n.factorial : F)) * response E G n j := by
  rw [Matrix.mul_apply, coeff_total, response, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [constantMatrix, Matrix.of_apply, coeff_mul_C, packet, Matrix.of_apply,
    show -(Z i * E k) = Z i * negative E k by rw [negative, mul_neg],
    pulse, coeff_pow _ h, mul_pow]
  ring

theorem Aligned.early (a : Aligned E G) (Z : Fin 4 → F) (i j : Fin 4)
    {n : ℕ} (h : n < 4) (hne : n ≠ j.val) :
    ((packet Z E * constantMatrix G) i j).coeff n = 0 := by
  rw [mixed_coeff _ _ _ _ _ (by omega : n ≤ 5), a.low n h, ite_eq_right hne, mul_zero]

theorem Aligned.leading (a : Aligned E G) (Z : Fin 4 → F) (i j : Fin 4) :
    ((packet Z E * constantMatrix G) i j).coeff j.val = Z i ^ j.val := by
  have n : (j.val.factorial : F) ≠ 0 := by fin_cases j <;> decide
  rw [mixed_coeff _ _ _ _ _ (by omega : j.val ≤ 5), a.low _ j.isLt, ite_eq_left rfl,
    div_mul_cancel₀ _ n]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
