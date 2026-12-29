module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.LinearAlgebra.Trace

public section

/- Integrate only scalar entries of a continuous finite matrix. The trace
   calculation uses a retraction onto the given fixed space. -/
noncomputable section
namespace BHP9.Packing.Quarter
open MeasureTheory

variable {J : Type} [Fintype J] [DecidableEq J]

theorem retract (P : Matrix J J ℂ) (V : Submodule ℂ (J → ℂ))
    (maps : ∀ v, P.mulVec v ∈ V) (fixes : ∀ v ∈ V, P.mulVec v = v) :
    P.trace = (Module.finrank ℂ V : ℂ) := by
  let f : (J → ℂ) →ₗ[ℂ] V :=
    { toFun := fun x => ⟨P.toLin' x, maps x⟩
      map_add' := fun x y => Subtype.ext (map_add P.toLin' x y)
      map_smul' := fun a x => Subtype.ext (map_smul P.toLin' a x) }
  have a : V.subtype.comp f = P.mulVecLin := by
    apply LinearMap.ext
    intro v
    rfl
  have b : f.comp V.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (fixes v.val v.property)
  rw [← Matrix.trace_mulVecLin_eq, ← a, LinearMap.trace_comp_comm' f V.subtype, b,
      LinearMap.trace_id]

variable {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle]
    (ν : Measure Circle) [IsProbabilityMeasure ν]

/-- Entrywise integral of a matrix-valued function over the circle. -/
def mean (F : Circle → Matrix J J ℂ) : Matrix J J ℂ :=
  Matrix.of fun i j => ∫ z, F z i j ∂ν

omit [DecidableEq J] in
theorem before (B : Matrix J J ℂ) {F : Circle → Matrix J J ℂ}
    (cf : Continuous F) : B * mean ν F = mean ν (fun z => B * F z) := by
  apply Matrix.ext
  intro i j
  have h (k : J) : Integrable (fun z => B i k * F z k j) ν :=
    integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ
      (continuous_const.mul (cf.matrix_elem k j)).continuousOn)
  change (B * mean ν F) i j = ∫ z, (B * F z) i j ∂ν
  simp only [Matrix.mul_apply, mean, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ (f := fun k z => B i k * F z k j) (fun k _ => h k)]
  simp only [integral_const_mul]

omit [DecidableEq J] in
theorem vector {F : Circle → Matrix J J ℂ} (cf : Continuous F)
    (v : J → ℂ) (fix : ∀ z, (F z).mulVec v = v) : (mean ν F).mulVec v = v := by
  funext i
  have h (k : J) : Integrable (fun z => F z i k * v k) ν :=
    integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ
      ((cf.matrix_elem i k).mul continuous_const).continuousOn)
  have hv (z : Circle) : ∑ k, F z i k * v k = v i := congrFun (fix z) i
  change ∑ k, (∫ z, F z i k ∂ν) * v k = v i
  calc
    _ = ∫ z, ∑ k, F z i k * v k ∂ν := by
      rw [integral_finsetSum Finset.univ (f := fun k z => F z i k * v k) (fun k _ => h k)]
      simp only [integral_mul_const]
    _ = _ := by simp only [hv,integral_const,probReal_univ,one_smul]

omit [DecidableEq J] in
theorem trace {F : Circle → Matrix J J ℂ} (cf : Continuous F) :
    (mean ν F).trace = ∫ z, (F z).trace ∂ν := by
  change ∑ k, (∫ z, F z k k ∂ν) = ∫ z, ∑ k, F z k k ∂ν
  exact (integral_finsetSum Finset.univ (f := fun k z => F z k k)
    (fun k _ => integrableOn_univ.mp (ContinuousOn.integrableOn_compact
      isCompact_univ (cf.matrix_elem k k).continuousOn))).symm

variable [MeasurableMul Circle] [Measure.IsMulRightInvariant ν]

omit [DecidableEq J] in
theorem translates (B : Matrix J J ℂ) {F : Circle → Matrix J J ℂ}
    (cf : Continuous F) (z₀ : Circle) (h : ∀ z, B * F z = F (z * z₀)) :
    B * mean ν F = mean ν F := by
  rw [before ν B cf]
  apply Matrix.ext
  intro i j
  change (∫ z, (B * F z) i j ∂ν) = ∫ z, F z i j ∂ν
  simp only [h]
  exact integral_mul_right_eq_self (μ := ν) (fun z => F z i j) z₀

end BHP9.Packing.Quarter
end
