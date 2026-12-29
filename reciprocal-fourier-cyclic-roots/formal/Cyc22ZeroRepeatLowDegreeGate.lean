module

public import Cyc22ZeroRepeatExpPowers
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

/-- Sum of the representatives of the selected exponents. -/
@[expose] def subsetDegree (s : Finset (Fin 9)) : ℕ := ∑ a ∈ s, a.val

/-- The actual exponent subsets through absolute degree 14; these are 12 sets,
not masks, sorted implicitly by the source ordered embedding. -/
@[expose] def exponentSubsetsThrough14 : Finset (Finset (Fin 9)) :=
  {{0,1,2,3,4}, {0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5},
   {0,1,2,3,7}, {0,1,2,4,6}, {0,1,3,4,5},
   {0,1,2,3,8}, {0,1,2,4,7}, {0,1,2,5,6}, {0,1,3,4,6}, {0,2,3,4,5}}

theorem exponent_subsets_through14 :
    (((Finset.univ : Finset (Fin 9)).powersetCard 5).filter fun s => subsetDegree s ≤ 14) =
      exponentSubsetsThrough14 := by decide

theorem sorted_tuple_degree (s : Finset (Fin 9)) (h : s.card = 5) :
    (∑ i : Fin 5, (s.orderEmbOfFin h i).val) = subsetDegree s := by
  calc
    _ = ∑ a ∈ Finset.univ.image (s.orderEmbOfFin h), a.val :=
      (Finset.sum_image (s.orderEmbOfFin h).injective.injOn).symm
    _ = _ := by rw [Finset.image_orderEmbOfFin_univ]; rfl

/-- Factor the known row T-powers out of a selected right minor. This
keeps the original right column labels and does not evaluate alternant ratios. -/
theorem row_grading_det {R : Type*} [CommRing R]
    (a : Fin 5 → ℕ) (B : Matrix (Fin 5) (Fin 5) R[X]) :
    (Matrix.of fun i j => X^(a i) * B i j).det =
      X^(∑ i, a i) * B.det := by
  have h : (Matrix.of fun i j => X^(a i) * B i j) =
      Matrix.diagonal (fun i => X^(a i)) * B := by
    ext i j
    rw [Matrix.diagonal_mul]; rfl
  rw [h,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]

end RF.CyclicRootRoles.At22.ZeroRepeat

end
