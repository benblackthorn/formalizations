module

public import Cyc22OneRepeatCircularThirty
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open ZeroRepeat (inverseEvaluationRoot)
open RF.CyclicRootRoles.At22.OneRepeatCircular

/-- Same source, all complex primitive q, not a mod1013 determinant.
This gives the precise signed normalized B3 seed for the physical
kernel bridge. Subtype orders are caller-owned but checked against
the two literal lists, and row/column endpoint labels are equal only
in these already normalized coordinates. -/
theorem normalized_B3_h4_integral_zero
    (q : C22ProjectiveRoot)
    (z : Fin 5 ≃ ↥({0,1,4,7,10} : Finset K))
    (a : Fin 4 ≃ ↥({2,3,5,6} : Finset K))
    (rz : (fun i => (z i).val)=(![0,1,4,7,10] : Fin 5 → K))
    (ra : (fun i => (a i).val)=(![2,3,5,6] : Fin 4 → K)) :
    aeval (inverseEvaluationRoot q)
      (integralBordered ({4,10,1} : Finset K) 4 10 1 z a).det=0 := by
  apply (circularBorder_det_zero_iff q 4 10 1 (by decide)
    (show ({4,10,1} : Finset K).erase 4={10,1} by decide) z a).mpr
  rw [rz,ra]
  exact normalized_row_19

theorem normalized_B3_h7_integral_zero
    (q : C22ProjectiveRoot)
    (z : Fin 5 ≃ ↥({0,1,4,7,10} : Finset K))
    (a : Fin 4 ≃ ↥({5,6,8,9} : Finset K))
    (rz : (fun i => (z i).val)=(![0,1,4,7,10] : Fin 5 → K))
    (ra : (fun i => (a i).val)=(![5,6,8,9] : Fin 4 → K)) :
    aeval (inverseEvaluationRoot q)
      (integralBordered ({7,10,1} : Finset K) 7 10 1 z a).det=0 := by
  apply (circularBorder_det_zero_iff q 7 10 1 (by decide)
    (show ({7,10,1} : Finset K).erase 7={10,1} by decide) z a).mpr
  rw [rz,ra]
  exact normalized_row_20

/-- Small exact matrix lemma: noninjectivity yields a nonzero right
kernel. Does not assume any exact corank or left kernel. -/
private theorem vector_of_singular (M : Matrix (Fin 5) (Fin 5) ℂ) (d : M.det=0) :
    ∃ x : Fin 5 → ℂ, (∃ i,x i≠0) ∧ M.mulVec x=0 := by
  classical
  by_contra nn
  have inj : Function.Injective M.mulVec := by
    intro x y e
    have ex : M.mulVec (x-y)=0 := by
      rw [← Matrix.mulVecLin_apply,map_sub]
      change M.mulVec x-M.mulVec y=0
      rw [e,sub_self]
    apply sub_eq_zero.mp
    funext i
    by_contra h
    exact nn ⟨x-y,⟨i,h⟩,ex⟩
  have munit := Matrix.mulVec_injective_iff_isUnit.mp inj
  have dunit := (Matrix.isUnit_iff_isUnit_det M).mp munit
  rw [d] at dunit
  exact not_isUnit_zero dunit

private theorem det_map_zero (W : ℂ) (M : Matrix (Fin 5) (Fin 5) ℤ[X])
    (d : aeval W M.det = 0) :
    (M.map (aeval W).toRingHom).det = 0 := by
  change (aeval W).toRingHom M.det = 0 at d
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at d
  exact d

/-- Undo the cleared W^200 in the coefficient of the corresponding
single tagged column, not by altering any of the four actual H columns. -/
theorem bordered_kernel_of_integral_eval_zero
    (q : C22ProjectiveRoot) {N Z H : Finset K} (h l r : K) (lr : l≠r)
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H)
    (d : aeval (inverseEvaluationRoot q) (integralBordered N h l r z a).det=0) :
    ∃ g : ↥H ⊕ Unit → ℂ, (∃ j,g j≠0) ∧
      ∀ v : ↥Z, (∑ j,borderedEntry q Z H N h l r v j*g j)=0 := by
  classical
  let W := inverseEvaluationRoot q
  let M := (integralBordered N h l r z a).map (aeval W).toRingHom
  have md : M.det=0 := det_map_zero W (integralBordered N h l r z a) d
  obtain ⟨x,⟨i,hi⟩,hx⟩ := vector_of_singular M md
  let g : ↥H ⊕ Unit → ℂ :=
    Sum.elim (fun j => x (a.symm j).castSucc) (fun _ => W^200*x (Fin.last 4))
  refine ⟨g,?_,?_⟩
  · revert hi
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hi
      exact ⟨.inr (),mul_ne_zero (border_shift_nonzero q) hi⟩
    · intro hi
      refine ⟨.inl (a k),?_⟩
      simpa only [g,Sum.elim_inl,Equiv.symm_apply_apply] using hi
  · intro v
    have read := congrFun hx (z.symm v)
    have hrow : M = fun i j => Fin.lastCases
        (W^200*borderedEntry q Z H N h l r (z i) (.inr ()))
        (fun k => borderedEntry q Z H N h l r (z i) (.inl (a k))) j :=
      integralBordered_eval q N h l r lr z a
    rw [hrow] at read
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Equiv.apply_symm_apply] at read
    rw [Fin.sum_univ_castSucc] at read
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last] at read
    rw [Fintype.sum_sum_type]
    simp only [g,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    have hsum := a.sum_comp (fun j : ↥H =>
      borderedEntry q Z H N h l r v (.inl j)*x (a.symm j).castSucc)
    simp only [Equiv.symm_apply_apply] at hsum
    rw [← hsum]
    linear_combination read

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
