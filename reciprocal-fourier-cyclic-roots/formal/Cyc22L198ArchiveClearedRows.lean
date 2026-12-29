module

public import Cyc22L198ArchivePointTransport
public import Cyc22L198Forms
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace RFPalomar.Boundary
open MvPolynomial
open scoped BigOperators
noncomputable section

/-- Evaluation of the literal affine chart at a normalized ambient point. -/
theorem chartCoordinate_eval_normalized {A I : Type*} (D : Arrangement A I)
    (x : A → ℂ) (hx : x D.coordinate = 1) (k : A) :
    eval (fun a : D.Free => x a.val) (D.chartCoordinate k) = x k := by
  classical
  by_cases h : k = D.coordinate
  · subst k
    simp [chartCoordinate, hx]
  · simp [chartCoordinate, h]

/-- The archived cleared row is the actual product of all forms times the
free logarithmic row, in any of the local rings in which the forms are units. -/
theorem clearedCriticalRow_map_mul {A I T : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    [CommRing T] [Algebra ℂ T] (D : Arrangement A I)
    (g : MvPolynomial D.Free ℂ →ₐ[ℂ] T)
    (units : ∀ j, IsUnit (g (D.chartForm j))) (i : D.Free) :
    g (D.clearedCriticalRow i) = g D.denominator *
      ∑ j, algebraMap ℂ T (D.weight j * D.form j (axis i.val)) *
        Ring.inverse (g (D.chartForm j)) := by
  have erase (j : I) : g (∏ k ∈ (Finset.univ : Finset I).erase j, D.chartForm k) =
      g D.denominator * Ring.inverse (g (D.chartForm j)) := by
    have prod : g (D.chartForm j) *
        g (∏ k ∈ (Finset.univ : Finset I).erase j, D.chartForm k) = g D.denominator := by
      rw [← map_mul, denominator, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply (units j).mul_left_cancel
    exact prod.trans (by rw [mul_left_comm, Ring.mul_inverse_cancel _ (units j), mul_one])
  simp only [clearedCriticalRow, map_sum, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [erase]
  ring

/-- At the same pole-free stationary point all actual cleared rows vanish. -/
theorem clearedCriticalRow_eval_stationary {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (D : Arrangement A I) (x : A → ℂ) (hx : x D.coordinate = 1)
    (stationary : D.PoleFreeStationary x) (i : D.Free) :
    eval (fun k : D.Free => x k.val) (D.clearedCriticalRow i) = 0 := by
  let a (k : D.Free) := x k.val
  let g : MvPolynomial D.Free ℂ →ₐ[ℂ] ℂ := aeval a
  have read (j : I) : g (D.chartForm j) = D.form j x := by
    have axis_sum : (∑ k : A, x k • axis k) = x := by
      classical
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [axis, Pi.smul_apply, smul_eq_mul]
      · intro b _ hb
        simp [axis, Pi.smul_apply, smul_eq_mul,
          Legendre.Kary.Signed.Laurent.FourierNewton.coordinateVector_of_ne hb.symm]
      · simp
    have expansion : ∑ k : A, D.form j (axis k) * x k = D.form j x := by
      calc
        _ = D.form j (∑ k : A, x k • axis k) := by
          simp [map_sum, smul_eq_mul, mul_comm]
        _ = _ := congrArg (D.form j) axis_sum
    change eval a (D.chartForm j) = D.form j x
    simp only [chartForm, map_sum, map_mul, eval_C, a, chartCoordinate_eval_normalized D x hx]
    exact expansion
  have units (j : I) : IsUnit (g (D.chartForm j)) := isUnit_iff_ne_zero.mpr
    ((read j).symm ▸ stationary.1 j)
  change g (D.clearedCriticalRow i) = 0
  rw [clearedCriticalRow_map_mul D g units i]
  have row : (∑ j, algebraMap ℂ ℂ (D.weight j * D.form j (axis i.val)) *
      Ring.inverse (g (D.chartForm j))) = 0 := by
    simpa [read, Ring.inverse_eq_inv, div_eq_mul_inv, mul_assoc] using stationary.2 (axis i.val)
  rw [row, mul_zero]

end
end RFPalomar.Boundary

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
open RFPalomar.Boundary (Arrangement Free PolynomialPointAlgebra chartCoordinate clearedCriticalRow
  denominator PoleFreeStationary chartCoordinate_eval_normalized clearedCriticalRow_map_mul)
open scoped BigOperators
noncomputable section

/-- The free variables of the same archived zero chart, interpreted in the
native critical algebra with its original labels. -/
def archiveFreeIntoFibre (D : Arrangement G Mark) (w : Weight) :
    MvPolynomial D.Free ℂ →ₐ[ℂ] Fibre w :=
  aeval (fun j : D.Free => Ideal.Quotient.mk (criticalIdeal w) (xVar j.val))

/-- Interpret the native position and inverse variables in the actual
archived, cleared-row local quotient. No quotient has been reduced. -/
def nativeToArchiveCleared (D : Arrangement G Mark) (w : Weight)
    (d0 : D.coordinate = 0)
    (coeff : ∀ j k, D.form j (RFPalomar.Boundary.axis k) = coefficient j k)
    (weights : D.weight = w) (x : Vec) (x0 : x 0 = 1)
    (pole : ∀ j, form j x ≠ 0) :
    Fibre w →ₐ[ℂ] PolynomialPointAlgebra D.clearedCriticalRow (fun k => x k.val) := by
  let a (k : D.Free) := x k.val
  let g := archivePointPolynomial D.clearedCriticalRow a
  let u (k : G) := g (D.chartCoordinate k)
  let L (j : Mark) := g (RFPalomar.Boundary.chartForm D j)
  let v (j : Mark) := Ring.inverse (L j)
  let E := aeval (R := ℂ) (Sum.elim u v)
  have xD : x D.coordinate = 1 := by simpa only [d0] using x0
  have evalForm (j : Mark) : eval a (RFPalomar.Boundary.chartForm D j) = form j x := by
    simp only [RFPalomar.Boundary.chartForm, form, map_sum, map_mul, eval_C, a,
      chartCoordinate_eval_normalized D x xD, coeff]
  have units (j : Mark) : IsUnit (L j) := archive_point_polynomial_unit _ a _
    (by rw [evalForm]; exact pole j)
  have den : IsUnit (g D.denominator) := by
    apply archive_point_polynomial_unit
    simp only [RFPalomar.Boundary.denominator, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [evalForm]; exact pole j
  have EvalForm (j : Mark) : E (chartForm j) = L j := by
    simp only [E, chartForm, xVar, map_sum, map_mul, aeval_X, Sum.elim_inl,
      L, RFPalomar.Boundary.chartForm, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, u, coeff]
  have killed : criticalIdeal w ≤ RingHom.ker E.toRingHom := by
    apply Ideal.span_le.mpr
    rintro f (rfl | ⟨j, rfl⟩ | ⟨k, hk, rfl⟩)
    · change E (xVar 0 - 1) = 0
      simp [E, xVar, u, chartCoordinate, d0]
    · change E (chartForm j * inverseVar j - 1) = 0
      have invRead : E (inverseVar j) = v j := by
        simp only [E, inverseVar, aeval_X, Sum.elim_inr]
      rw [map_sub, map_mul, EvalForm, invRead, map_one]
      change L j * Ring.inverse (L j) - 1 = 0
      rw [Ring.mul_inverse_cancel _ (units j), sub_self]
    · change E (logarithmic w k) = 0
      let i : D.Free := ⟨k, by simpa only [d0] using hk⟩
      have row : g (D.clearedCriticalRow i) = 0 :=
        archive_point_polynomial_row_zero D.clearedCriticalRow a i
      have form : E (logarithmic w k) =
          ∑ j, algebraMap ℂ _ (D.weight j * D.form j (RFPalomar.Boundary.axis i.val)) * v j := by
        simp only [E, logarithmic, map_sum, map_mul, aeval_C, inverseVar, aeval_X,
          Sum.elim_inr, weights, i, coeff]
      apply den.mul_left_cancel
      rw [form, mul_zero, ← clearedCriticalRow_map_mul
        (T := PolynomialPointAlgebra D.clearedCriticalRow a) D g units i]
      exact row
  exact Ideal.Quotient.liftₐ _ E fun f hf => killed hf

theorem native_to_archive_position (D : Arrangement G Mark) (w : Weight)
    (d0 : D.coordinate = 0)
    (coeff : ∀ j k, D.form j (RFPalomar.Boundary.axis k) = coefficient j k)
    (weights : D.weight = w) (x : Vec) (x0 : x 0 = 1)
    (pole : ∀ j, form j x ≠ 0) (k : G) :
    nativeToArchiveCleared D w d0 coeff weights x x0 pole
      (Ideal.Quotient.mk (criticalIdeal w) (xVar k)) =
        archivePointPolynomial D.clearedCriticalRow (fun j => x j.val) (D.chartCoordinate k) := by
  unfold nativeToArchiveCleared xVar
  erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  simp only [AlgHom.coe_toRingHom, aeval_X, Sum.elim_inl]

theorem native_to_archive_inverse (D : Arrangement G Mark) (w : Weight)
    (d0 : D.coordinate = 0)
    (coeff : ∀ j k, D.form j (RFPalomar.Boundary.axis k) = coefficient j k)
    (weights : D.weight = w) (x : Vec) (x0 : x 0 = 1)
    (pole : ∀ j, form j x ≠ 0) (j : Mark) :
    nativeToArchiveCleared D w d0 coeff weights x x0 pole
      (Ideal.Quotient.mk (criticalIdeal w) (inverseVar j)) =
        Ring.inverse (archivePointPolynomial D.clearedCriticalRow (fun k => x k.val)
          (RFPalomar.Boundary.chartForm D j)) := by
  unfold nativeToArchiveCleared inverseVar
  erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  simp only [AlgHom.coe_toRingHom, aeval_X, Sum.elim_inr]

/-- At the literal same normalized position, the native critical stalk and
the archived cleared-row local quotient give the same scalar algebra. -/
def archiveClearedPointScalar (D : Arrangement G Mark) (w : Weight)
    (d0 : D.coordinate = 0)
    (coeff : ∀ j k, D.form j (RFPalomar.Boundary.axis k) = coefficient j k)
    (weights : D.weight = w) (x : Vec) (x0 : x 0 = 1)
    (pole : ∀ j, form j x ≠ 0) (stationary : D.PoleFreeStationary x)
    (native : Fibre w →ₐ[ℂ] ℂ)
    (readx : ∀ k, native (Ideal.Quotient.mk (criticalIdeal w) (xVar k)) = x k)
    (readv : ∀ j, native (Ideal.Quotient.mk (criticalIdeal w) (inverseVar j)) =
      (form j x)⁻¹)
    (scalar :
      let p := RingHom.ker native.toRingHom
      letI : p.IsPrime := RingHom.ker_isPrime native.toRingHom
      Localization.AtPrime p ≃ₐ[ℂ] ℂ) :
    PolynomialPointAlgebra D.clearedCriticalRow (fun k => x k.val) ≃ₐ[ℂ] ℂ := by
  let a (k : D.Free) := x k.val
  let g := archivePointPolynomial D.clearedCriticalRow a
  let f := nativeToArchiveCleared D w d0 coeff weights x x0 pole
  have xD : x D.coordinate = 1 := by simpa only [d0] using x0
  have zero (j : D.Free) : eval a (D.clearedCriticalRow j) = 0 :=
    RFPalomar.Boundary.clearedCriticalRow_eval_stationary D x xD stationary j
  let v := archivePointEvaluation D.clearedCriticalRow a zero
  let insert := archiveFreeIntoFibre D w
  have inserts : f.comp insert = g := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, insert, archiveFreeIntoFibre, aeval_X, f,
      native_to_archive_position]
    rw [show D.chartCoordinate k.val = X k from by
      classical
      simp [chartCoordinate, k.property]]
  have evalForm (j : Mark) : eval a (RFPalomar.Boundary.chartForm D j) = form j x := by
    simp only [RFPalomar.Boundary.chartForm, form, map_sum, map_mul, eval_C, a,
      chartCoordinate_eval_normalized D x xD, coeff]
  have matchEval : v.comp f = native := by
    rw [← AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective ℂ (criticalIdeal w))]
    apply MvPolynomial.algHom_ext
    intro l
    rcases l with k | j
    · change v (f (Ideal.Quotient.mk (criticalIdeal w) (xVar k))) =
        native (Ideal.Quotient.mk (criticalIdeal w) (xVar k))
      unfold f v
      rw [native_to_archive_position, archive_point_evaluation_read,
        chartCoordinate_eval_normalized D x xD, readx]
    · change v (f (Ideal.Quotient.mk (criticalIdeal w) (inverseVar j))) =
        native (Ideal.Quotient.mk (criticalIdeal w) (inverseVar j))
      unfold f
      rw [native_to_archive_inverse, readv]
      let b := g (RFPalomar.Boundary.chartForm D j)
      have bu : IsUnit b := archive_point_polynomial_unit _ a _
        (by rw [evalForm]; exact pole j)
      have evb : v b = form j x := by
        simp only [v, b, g, archive_point_evaluation_read, evalForm]
      have e := congrArg v (Ring.mul_inverse_cancel b bu)
      rw [map_mul, map_one, evb] at e
      apply mul_left_cancel₀ (pole j)
      exact e.trans (mul_inv_cancel₀ (pole j)).symm
  exact archivePointScalarOfNative D.clearedCriticalRow a zero native insert f matchEval
    (DFunLike.congr_fun inserts) scalar

theorem archive_cleared_point_finrank (D : Arrangement G Mark) (w : Weight)
    (d0 : D.coordinate = 0)
    (coeff : ∀ j k, D.form j (RFPalomar.Boundary.axis k) = coefficient j k)
    (weights : D.weight = w) (x : Vec) (x0 : x 0 = 1)
    (pole : ∀ j, form j x ≠ 0) (stationary : D.PoleFreeStationary x)
    (native : Fibre w →ₐ[ℂ] ℂ)
    (readx : ∀ k, native (Ideal.Quotient.mk (criticalIdeal w) (xVar k)) = x k)
    (readv : ∀ j, native (Ideal.Quotient.mk (criticalIdeal w) (inverseVar j)) =
      (form j x)⁻¹)
    (scalar :
      let p := RingHom.ker native.toRingHom
      let : p.IsPrime := RingHom.ker_isPrime native.toRingHom
      Localization.AtPrime p ≃ₐ[ℂ] ℂ) :
    Module.finrank ℂ (PolynomialPointAlgebra D.clearedCriticalRow (fun k => x k.val)) = 1 :=
  (archiveClearedPointScalar D w d0 coeff weights x x0 pole stationary
    native readx readv scalar).toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℂ)

end
end RF.CyclicRootRoles.At22.Nearby
