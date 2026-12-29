module

import Cyc22ActualPureFourierRelationAntipodalSupport
import Cyc22DigitsLabel
import Cyc22Shared93Phase
public import Cyc22ZeroRepeatIntegralCorrectionRemainder
public import Cyc22BandEightZeroRepeatInverse
import Cyc22OneRepeatCorrection

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
  renaming c22_primitive_pow_eleven_eq_neg_one → half_turn
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Cyc22.Shared93 renaming cut_pow → reduce_power

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat

open Polynomial Matrix
open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (phase)
open RF.CyclicRootRoles.At22.ZeroRepeat

/-- The inverse of the actual order-eleven character at the supplied q. -/
noncomputable def inverseEvaluationRoot (q : C22ProjectiveRoot) : ℂ := (q.val^12)⁻¹

theorem inverseEvaluationRoot_primitive (q : C22ProjectiveRoot) :
    IsPrimitiveRoot (inverseEvaluationRoot q) 11 := (primitive q).inv

/-- Bounded integral address of a residue. -/
@[expose] def integralAddress (x : K) : Fin 11 := ⟨x.val,x.val_lt⟩

theorem integralAddress_injective : Function.Injective integralAddress :=
  fun _ _ h => ZMod.val_injective 11 (congrArg Fin.val h)

private theorem phase_product_nat (q : C22ProjectiveRoot) (x v : K) :
    phase q (x*v) = (q.val^12)^(x.val*v.val) := by
  rw [phase,ZMod.val_mul,reduce_power (primitive q).pow_eq_one]

theorem inverse_phase_product_nat (q : C22ProjectiveRoot) (x v : K) :
    phase q (-(x*v)) = inverseEvaluationRoot q ^ (x.val*v.val) := by
  have prod : phase q (-(x*v)) * phase q (x*v) = 1 := by
    rw [← AdjFold.Twelve.phase_add,neg_add_cancel,AdjFold.Twelve.phase_zero]
  calc
    _ = phase q (-(x*v)) * (phase q (x*v) * (phase q (x*v))⁻¹) := by
      rw [mul_inv_cancel₀ (AdjFold.Twelve.phase_ne q _),mul_one]
    _ = (phase q (x*v))⁻¹ := by rw [← mul_assoc,prod,one_mul]
    _ = _ := by rw [phase_product_nat,inverseEvaluationRoot,inv_pow]

theorem cleared_phase_product (q : C22ProjectiveRoot) (y v : K) :
    inverseEvaluationRoot q ^ (100-y.val*v.val) =
      inverseEvaluationRoot q ^ 100 * phase q (y*v) := by
  let W := inverseEvaluationRoot q
  have n : y.val*v.val ≤ 100 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ y.val_lt) (Nat.le_of_lt_succ v.val_lt)
  have e : W^(y.val*v.val) = (phase q (y*v))⁻¹ := by
    unfold W
    rw [phase_product_nat,inverseEvaluationRoot,inv_pow]
  calc
    _ = W^(100-y.val*v.val) * ((phase q (y*v))⁻¹ * phase q (y*v)) := by
      rw [inv_mul_cancel₀ (AdjFold.Twelve.phase_ne q _),mul_one]
    _ = _ := by rw [← e,← mul_assoc,← pow_add,Nat.sub_add_cancel n]

theorem correction_at_inverse_root (q : C22ProjectiveRoot) :
    aeval (inverseEvaluationRoot q) elevenCorrection = (-11 : ℂ) := by
  let W := inverseEvaluationRoot q
  have img : (Finset.range 10).image (fun k => k+1) = Finset.Icc 1 10 := by
    ext k
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · intro h
      exact ⟨k-1,by omega,by omega⟩
  have prod :
      (∏ k ∈ Finset.Icc 1 10, (1-W^k)) =
        ∏ k ∈ Finset.range 10, (1-W^(k+1)) := by
    rw [← img,Finset.prod_image]
    intro a _ b _ h
    dsimp only at h
    omega
  rw [elevenCorrection,map_neg,map_prod]
  simp only [map_sub,map_one,map_pow,aeval_X]
  exact (congrArg Neg.neg prod.symm).trans
    (RF.CyclicRootRoles.At22.OneRepeatCorrection.neg_product_eq_neg_eleven
      (inverseEvaluationRoot_primitive q))

/-- Original subtype slots, with the two distinct tags retained even when
the values of an H key and a Y key agree. -/
@[expose] def orderedInverseSlot (H Y : Finset K) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y)
    (j : Fin 5) : ↥H ⊕ ↥Y :=
  Fin.lastCases (.inr (y 1))
    (fun c : Fin 4 => Fin.lastCases (.inr (y 0)) (fun k : Fin 3 => .inl (h k)) c) j

/-- Inverse entries read in the specified physical order. -/
@[expose] noncomputable def orderedPhysicalInverse
    (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => inverseEntry q Z H Y N (z i) (orderedInverseSlot H Y h y j)

private theorem short_eval
    (q : C22ProjectiveRoot) (x y : K) (N : Finset K) :
    aeval (inverseEvaluationRoot q)
      ((∑ v ∈ N.image integralAddress, 2*X^(100-(integralAddress y).val*v.val) *
         X^((integralAddress x).val*v.val)) +
       (if integralAddress x = integralAddress y then X^100 * elevenCorrection else 0) : ℤ[X]) =
      (2 * (∑ v ∈ N, phase q (-(x*v)) * phase q (y*v)) -
        (if x = y then 11 else 0)) * inverseEvaluationRoot q ^ 100 := by
  classical
  rw [Finset.sum_image integralAddress_injective.injOn,map_add,map_sum]
  have main :
      (∑ v ∈ N, aeval (inverseEvaluationRoot q)
        (2*X^(100-(integralAddress y).val*(integralAddress v).val) *
         X^((integralAddress x).val*(integralAddress v).val) : ℤ[X])) =
        (2 * (∑ v ∈ N, phase q (-(x*v)) * phase q (y*v))) *
          inverseEvaluationRoot q ^ 100 := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_mul,map_pow,map_ofNat,aeval_X,integralAddress]
    rw [cleared_phase_product,← inverse_phase_product_nat]
    ring
  rw [main]
  by_cases hit : x = y
  · subst y
    rw [ite_eq_left rfl,ite_eq_left rfl,map_mul,map_pow,aeval_X,correction_at_inverse_root]
    ring
  · rw [ite_eq_right (fun h => hit (integralAddress_injective h)),ite_eq_right hit,map_zero]
    ring

/-- Evaluation of the literal integral matrix is the actual complex inverse
matrix multiplied on the right by the two original column clearing factors. -/
theorem integralCorrectedFive_eval_matrix
    (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y) :
    (integralCorrectedFive (fun i => integralAddress (z i).val)
      (fun j => integralAddress (h j).val) (N.image integralAddress)
      (integralAddress (y 0).val) (integralAddress (y 1).val)).map
        (aeval (inverseEvaluationRoot q)) =
      orderedPhysicalInverse q Z H Y N z h y *
        Matrix.diagonal (fun j => if j = 3 ∨ j = 4 then inverseEvaluationRoot q ^ 100 else 1) := by
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [Matrix.map_apply,orderedPhysicalInverse,orderedInverseSlot,inverseEntry,
    integralCorrectedFive,addMinorityCorrections,actualFiveMainColumns]
  refine Fin.lastCases ?_ (fun c => ?_) j
  · simp only [
      show Fin.last 4 = 4 by rfl, ite_true, or_true]
    exact short_eval q (z i).val (y 1).val N
  · simp only [Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun t => ?_) c
    · simp only [Fin.lastCases_last,show (Fin.last 3).castSucc = 3 by rfl, ite_true, true_or]
      exact short_eval q (z i).val (y 0).val N
    · have h₃ : t.castSucc.castSucc ≠ 3 := by fin_cases t <;> decide
      have h₄ : t.castSucc.castSucc ≠ 4 := by fin_cases t <;> decide
      simp only [Fin.lastCases_castSucc,h₃,h₄,ite_false,or_self,add_zero,mul_one,
        map_pow,aeval_X,integralAddress,inverse_phase_product_nat]

theorem integralCorrectedFive_eval_det
    (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : Fin 5 ≃ ↥Z) (h : Fin 3 ≃ ↥H) (y : Fin 2 ≃ ↥Y) :
    aeval (inverseEvaluationRoot q)
      (integralCorrectedFive (fun i => integralAddress (z i).val)
        (fun j => integralAddress (h j).val) (N.image integralAddress)
        (integralAddress (y 0).val) (integralAddress (y 1).val)).det =
      (orderedPhysicalInverse q Z H Y N z h y).det * inverseEvaluationRoot q ^ 200 := by
  rw [AlgHom.map_det,AlgHom.mapMatrix_apply,integralCorrectedFive_eval_matrix,
    Matrix.det_mul,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,← pow_add]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ZeroRepeat
