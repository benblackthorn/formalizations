module

public import BHLinearDephase
public import Mathlib.Data.Matrix.Mul
public import BHP3OrderedCells

public section

/- Transposition of the physical row equations. No conjugation of
   the velocity or change of its ground field occurs. -/
noncomputable section
namespace BHP12Block
open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
variable (σ : K →+* ℂ) (A : Matrix I I ℂ) (X : Matrix I I K)

/-- Scalar multiple of the conjugate transpose of a complex matrix. -/
@[expose] def back (t : ℂ) (M : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun j i => t * conj (M i j)

/-- Matrix of entrywise products of the seed and the embedded phase velocities. -/
private def left : Matrix I I ℂ :=
  Matrix.of fun i j => A i j * σ (X i j)

/-- Scaled transpose of the velocities weighted by the conjugate seed entries. -/
private def right (t : ℂ) : Matrix I I ℂ :=
  Matrix.of fun j i => t * conj (A i j) * σ (X i j)

private theorem identity_rows (t : ℂ) (hx : X ∈ rows σ A) :
    left σ A X * back t A = A * right σ A X t := by
  apply Matrix.ext
  intro i k
  have zero :
      (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) = 0 := by
    by_cases h : i = k
    · subst k
      simp
    · exact hx i k h
  apply sub_eq_zero.mp
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  calc
    _ = t * (∑ j, A i j * conj (A k j) * (σ (X i j) - σ (X k j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [left,right,back,Matrix.of_apply]
      ring
    _ = 0 := by rw [zero, mul_zero]

/-- The weighted column identity follows by multiplying the row identity
    by the scaled adjoint on the left and by A on the right. -/
theorem column_zero {t : ℂ} (ht : t ≠ 0) (hA : back t A * A = 1)
    (hx : X ∈ rows σ A) (i k : I) :
    (∑ j, A j i * conj (A j k) * (σ (X j i) - σ (X j k))) = 0 := by
  have balance : back t A * left σ A X = right σ A X t * A := by
    calc
      _ = back t A * (left σ A X * back t A) * A := by
        rw [mul_assoc, mul_assoc, hA, mul_one]
      _ = _ := by rw [identity_rows σ A X t hx, ← mul_assoc, hA, one_mul]
  have l := congrArg (fun B : Matrix I I ℂ => B k i) balance
  change (back t A * left σ A X) k i = (right σ A X t * A) k i at l
  rw [← sub_eq_zero, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib] at l
  refine (mul_eq_zero.mp (show t * (∑ j, A j i * conj (A j k) *
      (σ (X j i) - σ (X j k))) = 0 from ?_)).resolve_left ht
  rw [Finset.mul_sum]
  refine Eq.trans ?_ l
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [left,right,back,Matrix.of_apply]
  ring

/-- Transpose a coefficient matrix while permuting its row and column indices. -/
@[expose] def turn {R : Type} (e f : Equiv.Perm I) (X : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => X (e j) (f i)

omit [Fintype I] [DecidableEq I] in
theorem turn_twice {R : Type} (e f : Equiv.Perm I) (X : Matrix I I R) :
    turn f.symm e.symm (turn e f X) = X := by
  apply Matrix.ext
  intro i j
  simp only [turn, Matrix.of_apply, Equiv.apply_symm_apply]

theorem turned_rows {t : ℂ} (ht : t ≠ 0) (hA : back t A * A = 1)
    (e f : Equiv.Perm I) (hx : X ∈ rows σ A) :
    turn e f X ∈ rows σ (turn e f A) := by
  intro i k _
  exact (Equiv.sum_comp e (fun j => A j (f i) * conj (A j (f k)) *
    (σ (X j (f i)) - σ (X j (f k))))).trans (column_zero σ A X ht hA hx (f i) (f k))

omit [Fintype I] [DecidableEq I] in
theorem turned_mark (e f : Equiv.Perm I) (o : I) (he : e o = o) (hf : f o = o)
    (hx : X ∈ anchored K o) : turn e f X ∈ anchored K o := by
  constructor
  · intro i
    change X (e o) (f i) = 0
    rw [he]
    exact hx.2 (f i)
  · intro j
    change X (e j) (f o) = 0
    rw [hf]
    exact hx.1 (e j)

end BHP12Block
