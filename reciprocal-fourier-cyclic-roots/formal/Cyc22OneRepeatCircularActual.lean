module

public import Cyc22OneRepeatCircularDet
public import Cyc22BandEightOneRepeatIntegralBordered

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
open scoped BigOperators
open ZeroRepeat (inverseEvaluationRoot inverseEvaluationRoot_primitive correction_at_inverse_root)
open RF.CyclicRootRoles.At22.ZeroRepeat
  (elevenCorrection shiftedCorrection integral_correction_comp)
open RF.CyclicRootRoles.At22.OneRepeatCircular

/-- The two terms from one actual exclusive column, with the native sign. -/
@[expose] def exclusiveTerms (v h l r z : K) : Terms :=
  [(z.val*v.val + (100-r.val*h.val) + (100-l.val*v.val), 2),
   (z.val*v.val + (100-l.val*h.val) + (100-r.val*v.val), -2)]

/-- The product correction evaluates to minus eleven at the same primitive
inverse root. These terms compute only exact primitive-root evaluation,
not the low coefficients of the unspecialized raw polynomial. -/
@[expose] def correctionTerms (h l r z : K) : Terms :=
  if z = l then [(100+(100-r.val*h.val), -11)]
  else if z = r then [(100+(100-l.val*h.val), 11)] else []

/-- Four actual complement columns, then the one corrected bordered column.
For the thirty rows l=10, r=1, the literal exclusive keys are 10 and 1. -/
@[expose] def circularBorder (h l r : K) (z : Fin 5 → K) (a : Fin 4 → K) :
    Matrix (Fin 5) (Fin 5) Terms :=
  fun i j => Fin.lastCases
    (exclusiveTerms l h l r (z i) ++ exclusiveTerms r h l r (z i) ++
      correctionTerms h l r (z i))
    (fun k => [((z i).val * (a k).val, 1)]) j

private theorem eval_exclusive {w : ℂ} (hw : w ^ (11 : ℕ) = 1)
    (v h l r z : K) :
    evalTerms w (exclusiveTerms v h l r z) =
      aeval w (2*longPower X z v*borderShort X h l r v) := by
  simp [exclusiveTerms, evalTerms, pow_reduce w hw, longPower, borderShort, clearPhase,
    pow_add, map_sub, map_ofNat]
  ring

private theorem eval_correction (q : C22ProjectiveRoot) (h l r z : K) :
    evalTerms (inverseEvaluationRoot q) (correctionTerms h l r z) =
      aeval (inverseEvaluationRoot q) (shiftedCorrection X 100 *
        borderCorrectionBasis X h l r z) := by
  let w := inverseEvaluationRoot q
  have hw := (inverseEvaluationRoot_primitive q).pow_eq_one
  have corr : aeval w (shiftedCorrection (X : ℤ[X]) 100) = (-11 : ℂ)*w^100 := by
    rw [← integral_correction_comp, comp_X, map_mul, map_pow, aeval_X]
    rw [show aeval w elevenCorrection = (-11 : ℂ) from correction_at_inverse_root q]
    ring
  change evalTerms w _ = aeval w _
  rw [map_mul, corr]
  by_cases el : z=l
  · simp [correctionTerms, evalTerms, borderCorrectionBasis, clearPhase, el, pow_reduce w hw,
      pow_add,mul_assoc]
  simp only [correctionTerms,borderCorrectionBasis,ite_eq_right el]
  by_cases er : z=r <;> simp [evalTerms,clearPhase,er,pow_reduce w hw,pow_add]; ring

theorem circularBorder_map_actual (q : C22ProjectiveRoot)
    {N Z H : Finset K} (h l r : K) (lr : l ≠ r)
    (exclusive : N.erase h = {l,r})
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    (circularBorder h l r (fun i => (z i).val) (fun j => (a j).val)).map
        (evalTerms (inverseEvaluationRoot q)) =
      (integralBordered N h l r z a).map (aeval (inverseEvaluationRoot q)).toRingHom := by
  let w := inverseEvaluationRoot q
  have hw := (inverseEvaluationRoot_primitive q).pow_eq_one
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change evalTerms w (exclusiveTerms l h l r (z i).val ++
      exclusiveTerms r h l r (z i).val ++ correctionTerms h l r (z i).val) =
      aeval w (borderMain X N h l r (z i).val + shiftedCorrection X 100 *
        borderCorrectionBasis X h l r (z i).val)
    rw [eval_append,eval_append,eval_exclusive hw,eval_exclusive hw,
      eval_correction q,← map_add,← map_add]
    rw [borderMain, exclusive, Finset.sum_insert (by simpa using lr), Finset.sum_singleton]
  · simp only [Matrix.map_apply, circularBorder, integralBordered, Fin.lastCases_castSucc]
    change evalTerms w [((z i).val.val * (a j).val.val,1)] =
      aeval w (longPower X (z i).val (a j).val)
    simp [evalTerms, longPower, pow_reduce w hw]

/-- Exact primitive determinant criterion, without a physical converse. -/
theorem circularBorder_det_zero_iff (q : C22ProjectiveRoot)
    {N Z H : Finset K} (h l r : K) (lr : l ≠ r)
    (exclusive : N.erase h = {l,r})
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    aeval (inverseEvaluationRoot q) (integralBordered N h l r z a).det = 0 ↔
      constantBuckets (detTerms 5
        (circularBorder h l r (fun i => (z i).val) (fun j => (a j).val))) := by
  change (aeval (inverseEvaluationRoot q) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
    (integralBordered N h l r z a).det = 0 ↔ _
  rw [RingHom.map_det]
  change ((integralBordered N h l r z a).map
    (aeval (inverseEvaluationRoot q)).toRingHom).det = 0 ↔ _
  rw [← circularBorder_map_actual q h l r lr exclusive z a]
  exact det_zero_iff (inverseEvaluationRoot_primitive q) 5 _

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
