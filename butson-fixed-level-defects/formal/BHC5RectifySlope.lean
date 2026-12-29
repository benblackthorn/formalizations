module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Normed.Ring.Units

public section

/-! The only analytic input is a strict derivative at the identity.
The projection p splits the tangent inclusion I over the REAL field.
In particular no differentiability of the old parametrization off zero
is required. The ambient multiplication need not be commutative. -/

noncomputable section
open Filter Set
open scoped Topology
namespace Butson.SheetMeasure.LocalVolume

/-- Parametrization of a multiplicative set near one with a split injective differential. -/
structure Slice (V R : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedRing R] [NormedAlgebra ℝ R] (K : Set R) where
  /-- The target set is closed under multiplication. -/
  mul : ∀ z ∈ K, ∀ w ∈ K, z * w ∈ K
  /-- Linear inclusion of model directions into the ambient algebra. -/
  I : V →L[ℝ] R
  /-- Continuous linear map recovering the model directions. -/
  p : R →L[ℝ] V
  /-- Applying the projection after the inclusion recovers each model vector. -/
  split : ∀ x, p (I x) = x
  /-- Original parametrization before straightening the projected coordinates. -/
  f : V → R
  /-- The origin gives the multiplicative identity. -/
  zero : f 0 = 1
  /-- At zero the inclusion is the strict derivative of the parametrization. -/
  slope : HasStrictFDerivAt f I 0
  /-- All parameter values belong to the target set. -/
  lands : ∀ v, f v ∈ K
  /-- Every small parameter neighborhood covers the target set near the identity. -/
  reach : ∀ A ∈ 𝓝 (0 : V), ∀ᶠ z in 𝓝 (1 : R), z ∈ K → ∃ v ∈ A, f v = z

namespace Slice
variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R] {K : Set R} (s : Slice V R K)

/-- Read the projected displacement from the multiplicative identity. -/
@[expose] def coord (z : R) : V := s.p (z - 1)

theorem coord_one : s.coord 1 = 0 := by rw [coord, sub_self, map_zero]

theorem continuous_coord : Continuous s.coord :=
  s.p.continuous.comp (continuous_id.sub continuous_const)

/-- Left-multiply the included tangent direction by an ambient element. -/
@[expose] def turn (z : R) : V →L[ℝ] R := (ContinuousLinearMap.mul ℝ R z).comp s.I

/-- Return the translated tangent vector to model coordinates by projection. -/
@[expose] def L (z : R) : V →L[ℝ] V := s.p.comp (s.turn z)

theorem turn_one : s.turn 1 = s.I := by
  apply ContinuousLinearMap.ext
  intro v
  change (1 : R) * s.I v = s.I v
  rw [one_mul]

theorem L_one : s.L 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change s.p ((1 : R) * s.I v) = v
  rw [one_mul, s.split]

variable [FiniteDimensional ℝ R]

theorem continuous_L : Continuous s.L := by
  let line : R →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := s.L
      map_add' := by
        intro z w
        apply ContinuousLinearMap.ext
        intro v
        change s.p ((z + w) * s.I v) = s.p (z * s.I v) + s.p (w * s.I v)
        rw [add_mul, map_add]
      map_smul' := by
        intro a z
        apply ContinuousLinearMap.ext
        intro v
        change s.p ((a • z) * s.I v) = a • s.p (z * s.I v)
        rw [smul_mul_assoc, map_smul] }
  exact line.continuous_of_finiteDimensional

variable [CompleteSpace V]

theorem open_unit : IsOpen {z : R | IsUnit (s.L z)} :=
  Units.isOpen.preimage s.continuous_L

theorem inverse_cont {z : R} (h : IsUnit (s.L z)) :
    ContinuousAt (fun w => Ring.inverse (s.L w)) z := by
  have h' : ContinuousAt Ring.inverse (s.L z) :=
    NormedRing.inverse_continuousAt h.unit
  exact h'.comp s.continuous_L.continuousAt

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ R] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem det_mul_inv {z : R} (h : IsUnit (s.L z)) :
    (s.L z).det * (Ring.inverse (s.L z)).det = 1 := by
  let a := s.L z
  let b := Ring.inverse a
  have det : (a.comp b).det = a.det * b.det :=
    LinearMap.det_comp a.toLinearMap b.toLinearMap
  change a.det * b.det = 1
  rw [← det]
  have id : a.comp b = ContinuousLinearMap.id ℝ V := Ring.mul_inverse_cancel a h
  rw [id]
  exact LinearMap.det_id (M := V) (A := ℝ)

omit [FiniteDimensional ℝ R] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem determinants {z : R} (h : IsUnit (s.L z)) :
    (s.L z).det ≠ 0 ∧ (Ring.inverse (s.L z)).det ≠ 0 := by
  have prod := s.det_mul_inv h
  constructor
  · intro bad
    rw [bad, zero_mul] at prod
    exact zero_ne_one prod
  · intro bad
    rw [bad, mul_zero] at prod
    exact zero_ne_one prod

/-- Invertible linear map obtained when the projected translation is a unit. -/
def linearTurn (z : R) (h : IsUnit (s.L z)) : V ≃ₗ[ℝ] V where
  toFun := s.L z
  invFun := (Ring.inverse (s.L z) : V →L[ℝ] V)
  map_add' := map_add (s.L z)
  map_smul' := map_smul (s.L z)
  left_inv v := congrArg (fun g : V →L[ℝ] V => g v) (Ring.inverse_mul_cancel (s.L z) h)
  right_inv v := congrArg (fun g : V →L[ℝ] V => g v) (Ring.mul_inverse_cancel (s.L z) h)

/-- Continuous linear equivalence for an invertible projected translation. -/
def equivTurn (z : R) (h : IsUnit (s.L z)) : V ≃L[ℝ] V :=
  (s.linearTurn z h).toContinuousLinearEquiv

omit [FiniteDimensional ℝ R] [CompleteSpace V] in
theorem equivTurn_forward (z : R) (h : IsUnit (s.L z)) :
    (s.equivTurn z h : V →L[ℝ] V) = s.L z := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

omit [FiniteDimensional ℝ R] [CompleteSpace V] in
theorem equivTurn_back (z : R) (h : IsUnit (s.L z)) :
    ((s.equivTurn z h).symm : V →L[ℝ] V) = Ring.inverse (s.L z) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

end Slice
end Butson.SheetMeasure.LocalVolume
end
