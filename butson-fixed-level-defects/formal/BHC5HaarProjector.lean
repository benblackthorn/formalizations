module

public import BHC5HaarPieces
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Compactness.Compact

import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

/-! Entrywise signed Haar averaging for one finite-dimensional action.
The represented group, not an ambient product or a second copy of
the same clock, is the domain of this probability. -/

noncomputable section
open MeasureTheory Set Filter
namespace Butson.SheetMeasure.Moments

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Common fixed vectors of all the representation matrices. -/
def fixed (A : G →* Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ g, (A g).toLin' v = v}
  zero_mem' := fun g => map_zero (A g).toLin'
  add_mem' := by
    intro v w h k g
    rw [map_add, h g, k g]
  smul_mem' := by
    intro a v h g
    rw [map_smul, h g]

theorem mem_fixed (A : G →* Matrix ι ι ℂ) (v : ι → ℂ) :
    v ∈ fixed A ↔ ∀ g : G, (A g).mulVec v = v := by
  change (∀ g : G, (A g).toLin' v = v) ↔ _
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (A : G →* Matrix ι ι ℂ)

/-- Matrix obtained by averaging entrywise, the fixed-space projection for Haar probability. -/
def projector : Matrix ι ι ℂ := Matrix.of fun i j => ∫ g, A g i j ∂μ

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
private theorem entries (ca : ∀ i j, Continuous fun g => A g i j) (i j : ι) :
    Integrable (fun g => A g i j) μ := by
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set G).Nonempty) (ca i j).norm.continuousOn
  refine (integrable_const (μ := μ) ‖A y i j‖).mono'
    (ca i j).aestronglyMeasurable (Eventually.of_forall ?_)
  exact fun x => (isMaxOn_iff.mp hy) x (Set.mem_univ _)

theorem invariant (ca : ∀ i j, Continuous fun g => A g i j) (x : G) :
    A x * projector μ A = projector μ A := by
  apply Matrix.ext
  intro i j
  calc
    _ = ∫ g, ∑ k : ι, A x i k * A g k j ∂μ := by
      rw [Matrix.mul_apply, integral_finsetSum Finset.univ
        (f := fun k g => A x i k * A g k j)
        (fun k _ => (entries μ A ca k j).const_mul _)]
      simp only [projector, Matrix.of_apply, integral_const_mul]
    _ = ∫ g, A (x * g) i j ∂μ := by simp only [map_mul, Matrix.mul_apply]
    _ = _ := integral_mul_left_eq_self (μ := μ) (fun g => A g i j) x

theorem is_projection (ca : ∀ i j, Continuous fun g => A g i j) :
    LinearMap.IsProj (fixed A) (projector μ A).toLin' := by
  constructor
  · intro v
    apply (mem_fixed A _).mpr
    intro g
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, invariant μ A ca g]
  · intro v hv
    have e := (mem_fixed A v).mp hv
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    funext i
    calc
      _ = ∫ g, (A g).mulVec v i ∂μ := by
        change (∑ j : ι, projector μ A i j * v j) =
          ∫ g, ∑ j : ι, A g i j * v j ∂μ
        rw [integral_finsetSum Finset.univ (f := fun j g => A g i j * v j)
          (fun j _ => (entries μ A ca i j).mul_const _)]
        simp only [projector, Matrix.of_apply, integral_mul_const]
      _ = _ := by simp only [e, integral_const, probReal_univ, one_smul]

theorem fixed_trace (ca : ∀ i j, Continuous fun g => A g i j) :
    (Module.finrank ℂ (fixed A) : ℂ) = average μ (fun g => (A g).trace) := by
  have p := is_projection μ A ca
  rw [← p.trace, Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]
  rw [Butson.SheetMeasure.average_eq_integral]
  simp only [Matrix.trace, Matrix.diag_apply, projector, Matrix.of_apply]
  exact (integral_finsetSum Finset.univ (f := fun i g => A g i i)
    (fun i _ => entries μ A ca i i)).symm

end Butson.SheetMeasure.Moments
end
