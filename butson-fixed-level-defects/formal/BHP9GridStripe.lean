module

public import BHP9GridProjection
public import BHP9GridPack
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

public section

/- Common fixed unit stripe -> uniform trace drop on the whole group. -/
noncomputable section
namespace BHP9.Packing
open Butson.TensorScale (traceValue)
open Butson.TensorScale.Index (gram cells deviation)

variable {J : Type} [Fintype J]

private theorem stripe_row (v w : J → ℂ) (hv : (∑ j, ‖v j‖^2) = 1) :
    ‖∑ j, w j * v j‖^2 ≤ ∑ j, ‖w j‖^2 := by
  have h : ‖∑ j, w j * v j‖ ≤ ∑ j, ‖w j‖ * ‖v j‖ := by
    simpa only [norm_mul] using (norm_sum_le Finset.univ (fun j => w j * v j))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖w j‖) (fun j => ‖v j‖)
  rw [hv, mul_one] at cs
  exact cs

private theorem origin_cost (x : J → ℂ) (hx : gram x x = 36) (z : ℂ) :
    cost x (fun i => z * x i) = ‖1-z‖^2 * 36 := by
  have hd := deviation x (fun _ => 0)
  rw [hx] at hd
  have hh : (∑ j, ‖x j‖^2) = 36 := by
    norm_num [gram] at hd
    exact hd
  unfold cost
  rw [← hh, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show x i - z*x i = (1-z)*x i by ring, norm_mul, mul_pow]

variable [DecidableEq J]

omit [DecidableEq J] in
theorem stripe_residual (X Y : Matrix J J ℂ) (v : J → ℂ)
    (hv : (∑ j, ‖v j‖^2) = 1) (hx : X.mulVec v = v) (hy : Y.mulVec v = v)
    (z : ℂ) : ‖1-z‖^2 ≤ cost (cells Y) (fun i => z * cells X i) := by
  have row (i : J) : (∑ j, (Y i j - z*X i j) * v j) = (1-z)*v i := by
    have ex : (∑ j, X i j * v j) = v i := congrFun hx i
    have ey : (∑ j, Y i j * v j) = v i := congrFun hy i
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ex, ey, one_mul]
  calc
    _ = ∑ i, ‖(1-z)*v i‖^2 := by
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, hv, mul_one]
    _ ≤ ∑ i, ∑ j, ‖Y i j - z*X i j‖^2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← row i]
      exact stripe_row v (fun j => Y i j - z*X i j) hv
    _ = _ := by
      unfold cost
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl

variable {G : Type} [Group G]

/-- Squared Frobenius distance between two matrices of the action. -/
@[expose] def chord (A : G →* Matrix J J ℂ) (x y : G) : ℝ :=
  cost (cells (A x)) (cells (A y))

theorem geometry (A : G →* Matrix J J ℂ) (card : Fintype.card J = 36)
    (unit : ∀ g, A g ∈ unitary (Matrix J J ℂ)) (v : J → ℂ)
    (hv : (∑ j, ‖v j‖^2) = 1) (pin : ∀ g, (A g).mulVec v = v) :
    Geometry (traceValue A) (chord A) 5328 := by
  refine ⟨by norm_num, fun _ _ => cost_nonneg _ _, fun _ _ _ => cost_triangle _ _ _, ?_⟩
  intro x y
  let z := traceValue A (x⁻¹*y)
  let w := fun p => z * cells (A x) p
  have hx := self_gram A unit card x
  have proj : cost (cells (A y)) w = 36*(1-‖z‖^2) :=
    projected hx (self_gram A unit card y) (cross_gram A unit card x y)
  have sh : ‖1-z‖^2 ≤ cost (cells (A y)) w :=
    stripe_residual (A x) (A y) v hv (pin x) (pin y) z
  have orig : cost (cells (A x)) w = ‖1-z‖^2 * 36 :=
    origin_cost _ hx z
  change chord A x y ≤ 5328 * (1 - ‖z‖)
  refine (cost_triangle (cells (A x)) (cells (A y)) w).trans ?_
  linarith only [proj,sh,orig,sq_nonneg (1 - ‖z‖)]

theorem ones_geometry (A : G →* Matrix J J ℂ) (card : Fintype.card J = 36)
    (unit : ∀ g, A g ∈ unitary (Matrix J J ℂ))
    (ones : ∀ g, (A g).mulVec (fun _ => 1) = (fun _ => 1)) :
    Geometry (traceValue A) (chord A) 5328 := by
  let v : J → ℂ := (6 : ℂ)⁻¹ • (fun _ => (1 : ℂ))
  refine geometry A card unit v ?_ ?_
  · simp only [v, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, card, nsmul_eq_mul, norm_inv, Complex.norm_ofNat]
    norm_num
  · intro g
    unfold v
    rw [Matrix.mulVec_smul, ones]

end BHP9.Packing
end
