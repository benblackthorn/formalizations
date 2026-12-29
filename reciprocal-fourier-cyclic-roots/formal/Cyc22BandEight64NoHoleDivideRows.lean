module

public import Mathlib.Algebra.Field.ZMod
public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

/-- Orders restart at zero in the dyad. -/
@[expose] def blockDeg (i : Fin 8) : ℕ :=
  if i.val < 6 then i.val else i.val-6

theorem blockDeg_long (r : Fin 6) : blockDeg (r.castAdd 2) = r.val :=
  ite_eq_left r.isLt

theorem blockDeg_short (r : Fin 2) : blockDeg (Fin.natAdd 6 r) = r.val := by
  have hn : ¬ (Fin.natAdd 6 r).val < 6 := Nat.not_lt.mpr (Nat.le_add_right 6 r.val)
  rw [blockDeg,ite_eq_right hn]
  exact Nat.add_sub_cancel_left 6 r.val

theorem blockDeg_total : (∑ i : Fin 8, blockDeg i) = 16 := by decide

variable {A M : Matrix (Fin 8) (Fin 8) F₁₁[X]}

/-- Exact polynomial equations. No inverse of X in a truncated ring. -/
@[expose] def Scales (A M : Matrix (Fin 8) (Fin 8) F₁₁[X]) : Prop :=
  ∀ i j, C ((blockDeg i).factorial : F₁₁) * A i j = X^(blockDeg i) * M i j

theorem scaled_of_low (low : ∀ i j k, k < blockDeg i → (A i j).coeff k = 0) :
    ∃ M, Scales A M := by
  have d : ∀ i j, ∃ p : F₁₁[X],
      C ((blockDeg i).factorial : F₁₁) * A i j = X^(blockDeg i) * p := by
    intro i j
    exact dvd_mul_of_dvd_right (X_pow_dvd_iff.mpr (low i j)) _
  choose f hf using d
  exact ⟨Matrix.of f,hf⟩

theorem Scales.coeff (h : Scales A M) (i j : Fin 8) (k : ℕ) :
    (M i j).coeff k =
      ((blockDeg i).factorial : F₁₁) * (A i j).coeff (k + blockDeg i) := by
  have e := congrArg (fun p : F₁₁[X] => p.coeff (k + blockDeg i)) (h i j)
  rw [coeff_X_pow_mul,coeff_C_mul] at e
  exact e.symm

/-- Cancel only after the equality is established inside the domain
F₁₁[X]. No coefficient calculation beyond degree nine is needed. -/
theorem Scales.ten (h : Scales A M) (ord : X^26 ∣ A.det) : X^10 ∣ M.det := by
  let W (i : Fin 8) : F₁₁[X] := C ((blockDeg i).factorial : F₁₁)
  have d : Matrix.diagonal W * A =
      Matrix.diagonal (fun i => X^(blockDeg i)) * M := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
    exact h i j
  have e := congrArg Matrix.det d
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum,blockDeg_total] at e
  obtain ⟨P,hP⟩ := ord
  refine ⟨(∏ i, W i) * P,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 16 (X_ne_zero (R := F₁₁)))
  rw [← e,hP,show 26 = 16 + 10 by decide,pow_add]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
