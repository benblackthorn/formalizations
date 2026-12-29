module

public import BHP12TracePeak
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import BHC5OrdinaryTrace

import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Columns travel forward: the column at j has its 1 at f j.
   Both the tensor product and the trace use every ordered position. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.PowerTrace
open Butson.SheetMeasure.Moments (tensor)

/-- Matrix sending the basis vector at `j` to the basis vector at `f j`. -/
@[expose] def move (f : Slot → Slot) : Matrix Slot Slot ℂ :=
  Matrix.of fun i j => if i = f j then 1 else 0

theorem move_id : move id = 1 := by
  apply Matrix.ext
  intro i j
  exact Matrix.one_apply.symm

theorem move_mul (f g : Slot → Slot) :
    move f * move g = move (f ∘ g) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change (∑ k, move f i k * (if k = g j then 1 else 0)) = move f i (g j)
  simp only [mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq' (g j) (move f i)

theorem move_trace (f : Slot → Slot) : (move f).trace = (hits f : ℂ) := by
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => f i = i), (1 : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      change (if i = f i then (1 : ℂ) else 0) = _
      simp only [eq_comm (a := i) (b := f i)]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

variable {J : Type} [Fintype J] [DecidableEq J]

theorem tensor_trace (r : ℕ) (A : Matrix J J ℂ) :
    (tensor r A).trace = A.trace ^ r := by
  calc
    _ = ∏ _ : Fin r, ∑ j : J, A j j :=
      (Fintype.prod_sum (κ := fun _ : Fin r => J) (fun _ j => A j j)).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

variable (E : Matrix J Slot ℂ) (L : Matrix Slot J ℂ)

/-- Tensor action of the mode transformation expressed in physical coordinates. -/
@[expose] def realized (r : ℕ) (f : Slot → Slot) :
    ((Fin r → J) → ℂ) →ₗ[ℂ] ((Fin r → J) → ℂ) :=
  Matrix.toLin' (tensor r (E * move f * L))

theorem realized_id (el : E * L = 1) (r : ℕ) (v : (Fin r → J) → ℂ) :
    realized E L r id v = v := by
  change (tensor r (E * move id * L)).mulVec v = v
  rw [move_id, Matrix.mul_one, el, map_one, Matrix.one_mulVec]

theorem realized_mul (leq : L * E = 1) (r : ℕ) (f g : Slot → Slot)
    (v : (Fin r → J) → ℂ) :
    realized E L r f (realized E L r g v) = realized E L r (f ∘ g) v := by
  have comp : E * move f * L * (E * move g * L) = E * move (f ∘ g) * L := by
    calc
      _ = (E * move f * (L * E)) * move g * L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [leq, Matrix.mul_one, Matrix.mul_assoc E (move f) (move g), move_mul]
  change (tensor r (E * move f * L)).mulVec
    ((tensor r (E * move g * L)).mulVec v) = (tensor r (E * move (f ∘ g) * L)).mulVec v
  rw [Matrix.mulVec_mulVec, ← map_mul, comp]

theorem realized_trace (leq : L * E = 1) (r : ℕ) (f : Slot → Slot) :
    LinearMap.trace ℂ _ (realized E L r f) = (hits f : ℂ)^r := by
  unfold realized
  rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq, tensor_trace,
    Matrix.trace_mul_comm (E * move f) L,
    ← Matrix.mul_assoc, leq, Matrix.one_mul, move_trace]

end Butson.DirectionLaw.Exceptional.PowerTrace
