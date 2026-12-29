module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Abel

public section

/- Polynomial interpolation on X itself. No diagonalizer, eigenvalue
   multiplicity, Galois descent or unrestricted phase model is assumed. -/
noncomputable section
namespace BHP9.Packing

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Reciprocal quadratic factor `X²-tX+I` of the cubic matrix relation. -/
@[expose] def lower (X : Matrix J J ℂ) (t : ℂ) : Matrix J J ℂ :=
  X^2 - t • X + 1

/-- The matrix is annihilated by `(x-1)(x²-tx+1)`. -/
@[expose] def cubic (X : Matrix J J ℂ) (t : ℂ) : Prop :=
  (X-1) * lower X t = 0

/-- Quadratic spectral projector for the root one, normalized by its value there. -/
def neutral (X : Matrix J J ℂ) (t : ℂ) : Matrix J J ℂ :=
  (2-t)⁻¹ • lower X t

/-- Isolate the eigenspace of `a` by removing the fixed component and the eigenvalue `b`. -/
def upper (X P : Matrix J J ℂ) (a b : ℂ) : Matrix J J ℂ :=
  (a-b)⁻¹ • ((X-P) - b • (1-P))

variable {X : Matrix J J ℂ} {t a b : ℂ}

theorem neutral_fixed (h : cubic X t) : X * neutral X t = neutral X t := by
  unfold cubic at h
  rw [sub_mul,one_mul,sub_eq_zero] at h
  rw [neutral, Matrix.mul_smul, h]

theorem neutral_scale (X : Matrix J J ℂ) (ht : (2 : ℂ)-t ≠ 0) :
    (2-t) • neutral X t = lower X t := by
  rw [neutral,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem complement (h : cubic X t) (ht : (2 : ℂ)-t ≠ 0) :
    X * (X-neutral X t) = t • (X-neutral X t) - (1-neutral X t) := by
  rw [mul_sub,neutral_fixed h]
  calc
    _ = lower X t + t • X - 1 - neutral X t := by
      rw [lower,pow_two]
      abel
    _ = _ := by
      rw [← neutral_scale X ht,sub_smul,two_smul,smul_sub]
      abel

theorem upper_eigen (h : cubic X t) (ht : (2 : ℂ)-t ≠ 0)
    (sum : a+b = t) (prod : a*b = 1) :
    X * upper X (neutral X t) a b = a • upper X (neutral X t) a b := by
  let P := neutral X t
  let S := (1 : Matrix J J ℂ) - P
  let T := X - P
  have es : X*S = T := by
    unfold S T P
    rw [mul_sub,mul_one,neutral_fixed h]
  have et : X*T = t • T - S := complement h ht
  have ew : X*(T - b • S) = a • (T - b • S) := by
    rw [mul_sub,Matrix.mul_smul,es,et,← sum,add_smul,smul_sub a T (b • S),
      smul_smul,prod,one_smul]
    abel
  change X * ((a-b)⁻¹ • (T - b • S)) = a • ((a-b)⁻¹ • (T - b • S))
  rw [Matrix.mul_smul,ew,smul_smul,smul_smul,mul_comm (a-b)⁻¹ a]

theorem lower_eigen (h : cubic X t) (ht : (2 : ℂ)-t ≠ 0)
    (sum : a+b = t) (prod : a*b = 1) (sep : a ≠ b) :
    let P := neutral X t
    let Q := upper X P a b
    X * (1-P-Q) = b • (1-P-Q) := by
  let P := neutral X t
  let Q := upper X P a b
  change X * (1-P-Q) = b • (1-P-Q)
  have up : X * Q = a • Q := upper_eigen h ht sum prod
  have fix : X * P = P := neutral_fixed h
  have read : (a-b) • Q = X-P-b • (1-P) := by
    unfold Q upper
    rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr sep),one_smul]
  rw [sub_smul] at read
  rw [mul_sub,mul_sub,mul_one,fix,up,smul_sub]
  calc
    _ = X-P-(a • Q-b • Q)-b • Q := by abel
    _ = _ := by rw [read]; abel

end BHP9.Packing
end
