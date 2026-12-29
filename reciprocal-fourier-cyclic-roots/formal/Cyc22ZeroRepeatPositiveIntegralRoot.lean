module

public import Cyc22ZeroRepeatPhysicalIntegralEvaluation
public import Cyc22BandEightZeroRepeatSingular
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Logic.Equiv.Fin.Basic

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat

open Polynomial Matrix
open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp)
open RF.CyclicRootRoles.At22.ZeroRepeat

/-- The change of basis is a reorder on the tagged sum, not a union of key sets. -/
def orderedInverseSlotEquiv (H Y : Finset K) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y) :
    Fin 5 ≃ (↥H ⊕ ↥Y) :=
  (finSumFinEquiv (m := 3) (n := 2)).symm.trans (Equiv.sumCongr h y)

theorem orderedInverseSlotEquiv_apply (H Y : Finset K) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y)
    (j : Fin 5) :
    orderedInverseSlotEquiv H Y h y j = orderedInverseSlot H Y h y j := by
  fin_cases j <;> rfl

private theorem physical_reindex_mulVec
    (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y)
    (f : (↥H ⊕ ↥Y) → ℂ) (i : Fin 5) :
    (orderedPhysicalInverse q Z H Y N z h y).mulVec
        (f ∘ orderedInverseSlotEquiv H Y h y) i =
      Matrix.mulVec (inverseEntry q Z H Y N) f (z i) := by
  simp only [Matrix.mulVec,dotProduct,orderedPhysicalInverse,Function.comp_apply,
    ← orderedInverseSlotEquiv_apply]
  exact Equiv.sum_comp (orderedInverseSlotEquiv H Y h y)
    (fun j => inverseEntry q Z H Y N (z i) j * f j)

theorem ordered_physical_det_zero_of_singular
    (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y)
    (hs : ¬ Function.Injective (Matrix.mulVec (inverseEntry q Z H Y N))) :
    (orderedPhysicalInverse q Z H Y N z h y).det = 0 := by
  by_contra hn
  apply hs
  intro f g hf
  have comp :
      f ∘ orderedInverseSlotEquiv H Y h y = g ∘ orderedInverseSlotEquiv H Y h y :=
    Matrix.mulVec_injective_of_det_ne_zero hn (by
      funext i
      rw [physical_reindex_mulVec,physical_reindex_mulVec,hf])
  funext j
  obtain ⟨k,rfl⟩ := (orderedInverseSlotEquiv H Y h y).surjective j
  exact congrFun comp k

/-- The exact integral determinant on the supplied original orders. -/
@[expose] noncomputable def orderedIntegralDet (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y) : ℤ[X] :=
  (integralCorrectedFive (fun i => integralAddress (z i).val)
    (fun j => integralAddress (h j).val) (N.image integralAddress)
    (integralAddress (y 0).val) (integralAddress (y 1).val)).det

/-- Same-q polynomial zero extracted from a positive width-eight physical
square of the original (6,2)/(5,3) no-repeat sector. -/
theorem positive_zero_repeat_integral_eval_zero
    (q : C22ProjectiveRoot) {U V : Shore}
    (pos : (U,V) ∈ positiveSites q 8 8)
    (u6 : majority U = 6) (v5 : majority V = 5) (hz : doubles V = 0) :
    ∃ a beta : Fin 2,
      let X := keys U a
      let Y := keys U (opp a)
      let C := keys V beta
      let N := keys V (opp beta)
      let H := omittedCols C N
      X.card = 6 ∧ Y.card = 2 ∧ C.card = 5 ∧ N.card = 3 ∧
      Disjoint C N ∧ H.card = 3 ∧
      ∃ (z : Fin 5 ≃ ↥(Xᶜ)) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y),
        aeval (inverseEvaluationRoot q) (orderedIntegralDet Xᶜ H Y N z h y) = 0 := by
  classical
  obtain ⟨a,beta,hX,hY,hC,hN,sep,hH,hZ,_,singular⟩ :=
    positive_zero_repeat_singular q pos u6 v5 hz
  let Y := keys U (opp a)
  let N := keys V (opp beta)
  let H := omittedCols (keys V beta) N
  let z : Fin 5 ≃ ↥((keys U a)ᶜ) := (Fintype.equivFinOfCardEq hZ).symm
  let h : Fin 3 ≃ ↥H := (Finset.equivFinOfCardEq hH).symm
  let y : Fin 2 ≃ ↥Y := (Finset.equivFinOfCardEq hY).symm
  refine ⟨a,beta,hX,hY,hC,hN,sep,hH,z,h,y,?_⟩
  rw [orderedIntegralDet,integralCorrectedFive_eval_det,
    ordered_physical_det_zero_of_singular q _ H Y N z h y singular,zero_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat
