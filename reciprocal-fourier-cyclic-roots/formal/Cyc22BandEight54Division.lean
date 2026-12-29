module

public import Cyc22BandEight64NoHoleEqualMeanField
public import Cyc22BandEight54Bank
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Factorial.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Orders restart at zero in the short block. -/
@[expose] def rowOrder (i : Fin 8) : ℕ :=
  if i.val < 5 then i.val else i.val-5

theorem rowOrder_long (r : Fin 5) : rowOrder (r.castAdd 3) = r.val :=
  ite_eq_left r.isLt

theorem rowOrder_short (r : Fin 3) : rowOrder (Fin.natAdd 5 r) = r.val := by
  have hn : ¬ (Fin.natAdd 5 r).val < 5 := Nat.not_lt.mpr (Nat.le_add_right 5 r.val)
  rw [rowOrder,ite_eq_right hn]
  exact Nat.add_sub_cancel_left 5 r.val

theorem rowOrder_total : (∑ i : Fin 8, rowOrder i) = 13 := by decide

variable {A M : Matrix (Fin 8) (Fin 8) F₁₁[X]}

/-- Exact polynomial equations. No inverse of X in a truncated ring. -/
@[expose] def Scaled (A M : Matrix (Fin 8) (Fin 8) F₁₁[X]) : Prop :=
  ∀ i j, C ((rowOrder i).factorial : F₁₁) * A i j = X^(rowOrder i) * M i j

theorem scaled_of_low (low : ∀ i j k, k < rowOrder i → (A i j).coeff k = 0) :
    ∃ M, Scaled A M := by
  have d : ∀ i j, ∃ p : F₁₁[X],
      C ((rowOrder i).factorial : F₁₁) * A i j = X^(rowOrder i) * p := by
    intro i j
    exact dvd_mul_of_dvd_right (X_pow_dvd_iff.mpr (low i j)) _
  choose f hf using d
  exact ⟨Matrix.of f,hf⟩

theorem Scaled.coeff (h : Scaled A M) (i j : Fin 8) (k : ℕ) :
    (M i j).coeff k =
      ((rowOrder i).factorial : F₁₁) * (A i j).coeff (k + rowOrder i) := by
  have e := congrArg (fun p : F₁₁[X] => p.coeff (k + rowOrder i)) (h i j)
  rw [coeff_X_pow_mul,coeff_C_mul] at e
  exact e.symm

/-- Cancel only after the equality is established inside the domain
F₁₁[X]. No coefficient calculation beyond degree nine is needed. -/
theorem Scaled.ten (h : Scaled A M) (ord : X^23 ∣ A.det) : X^10 ∣ M.det := by
  let W (i : Fin 8) : F₁₁[X] := C ((rowOrder i).factorial : F₁₁)
  have d : Matrix.diagonal W * A =
      Matrix.diagonal (fun i => X^(rowOrder i)) * M := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
    exact h i j
  have e := congrArg Matrix.det d
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum,rowOrder_total] at e
  obtain ⟨P,hP⟩ := ord
  refine ⟨(∏ i, W i) * P,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 13 (X_ne_zero (R := F₁₁)))
  rw [← e,hP,show 23 = 13 + 10 by decide,pow_add]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
