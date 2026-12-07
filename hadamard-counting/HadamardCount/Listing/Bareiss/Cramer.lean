/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Geometry
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Cramer numerators

`cramerCoeff G I i a` is the Cramer numerator: the determinant of `G[I,I]` with column `a`
replaced by `G[I,i]`. `cramer_residual` shows that when the rows `I` of a realization `A` span
all its rows, `det G[I,I] · G i j = ∑ a, cramerCoeff G I i a · G (I a) j` for `G = A Aᵀ`.
-/

public section

noncomputable section
open scoped BigOperators InnerProductSpace
namespace HadamardCount.Listing.Bareiss
open Matrix
variable {s : Type*} [Fintype s] [DecidableEq s] {m n : ℕ}

/-- Cramer numerator: determinant of `G[I, I]` with column `a` replaced by column `i`
restricted to `I`. -/
@[expose] def cramerCoeff (G : ZMat m m) (I : s → Fin m) (i : Fin m) (a : s) : ℤ :=
  (G.submatrix I I).cramer (fun l => G (I l) i) a

private theorem row_inner (A : ZMat m n) (i j : Fin m) :
    ⟪realRow A i,realRow A j⟫_ℝ = (rowGram A i j:ℝ) := by
  simp [realRow,PiLp.inner_apply,rowGram,Matrix.mul_apply,Matrix.transpose_apply,mul_comm]

/-- If the rows `I` of `A` span every row of `A`, then
`det G[I,I] · G i j = ∑ a, cramerCoeff G I i a · G (I a) j` for all `i` and `j`, where
`G = A Aᵀ`. -/
theorem cramer_residual (A : ZMat m n) (I : s → Fin m)
    (cover : ∀ i, realRow A i ∈ Submodule.span ℝ (Set.range (realRow A ∘ I)))
      (i j : Fin m) :
    ((rowGram A).submatrix I I).det * rowGram A i j =
      ∑ a, cramerCoeff (rowGram A) I i a * rowGram A (I a) j := by
  classical
  let G := rowGram A
  let P := G.submatrix I I
  let c := cramerCoeff G I i
  let E := Submodule.span ℝ (Set.range (realRow A ∘ I))
  let u := (P.det:ℝ) • realRow A i - ∑ a, (c a:ℝ) • realRow A (I a)
  have hmem : u ∈ E := by
    apply E.sub_mem (E.smul_mem _ (cover i))
    refine Submodule.sum_mem _ (fun a _ => E.smul_mem _ ?_)
    exact Submodule.subset_span ⟨a,rfl⟩
  have orth (a : s) : ⟪realRow A (I a),u⟫_ℝ = 0 := by
    have h := congrFun (Matrix.mulVec_cramer P (fun l => G (I l) i)) a
    have eq : (∑ l, c l * G (I a) (I l)) = P.det*G (I a) i := by
      simpa only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,cramerCoeff,c,
        P,Matrix.submatrix_apply,mul_comm] using h
    have eqr : (∑ l, (c l:ℝ) * (G (I a) (I l):ℝ)) = (P.det:ℝ)*(G (I a) i:ℝ) := by
      exact_mod_cast eq
    simp only [u,inner_sub_right,real_inner_smul_right,inner_sum,row_inner]
    exact sub_eq_zero.mpr eqr.symm
  have vanish (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ E) : ⟪x,u⟫_ℝ=0 := by
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨a,rfl⟩ := hy; exact orth a
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left,hy,hz,zero_add]
    | smul a y _ hy => rw [real_inner_smul_left,hy,mul_zero]
  have hu : u=0 := inner_self_eq_zero.mp (vanish u hmem)
  have hj := congrArg (fun y => ⟪y,realRow A j⟫_ℝ) hu
  simp only [u,inner_sub_left,real_inner_smul_left,sum_inner,row_inner,inner_zero_left,
    sub_eq_zero] at hj
  exact_mod_cast hj

end HadamardCount.Listing.Bareiss
