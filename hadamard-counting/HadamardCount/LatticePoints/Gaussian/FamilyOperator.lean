/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerWeights
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The operator of a family of vectors

`familyOperator B y = ∑_i ⟨B_i, y⟩ B_i` is the operator of the family `B`. The file gives
its inner products and the change of the quadratic form `familyQuadratic B` along a line.
-/

public section

noncomputable section
open Set
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- The operator `y ↦ ∑_i ⟨B_i, y⟩ B_i` of the family `B`. -/
@[expose]
def familyOperator (B : Fin d → E) (y : E) : E := ∑ i, ⟪B i,y⟫_ℝ • B i

theorem familyOperator_inner (B : Fin d → E) (y v : E) :
    ⟪familyOperator B y,v⟫_ℝ = ∑ i, ⟪B i,y⟫_ℝ * ⟪B i,v⟫_ℝ := by
  simp only [familyOperator,sum_inner,real_inner_smul_left]

theorem familyOperator_inner_self (B : Fin d → E) (y : E) :
    ⟪familyOperator B y,y⟫_ℝ = familyQuadratic B y := by
      simp only [familyOperator_inner,familyQuadratic,sq]

theorem familyQuadratic_along (B : Fin d → E) (v y : E) (t : ℝ) :
    familyQuadratic B (v-t • y) =
    familyQuadratic B v - 2*t*⟪familyOperator B y,v⟫_ℝ + t^2*familyQuadratic B y := by
  rw [familyOperator_inner]
  simp only [familyQuadratic,inner_sub_right,real_inner_smul_right,Finset.mul_sum,
    ←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end HadamardCount.LatticePoints
