module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.NhdsWithin

import BHC5DetSlope
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff

public section

/-! A genuine moving tangent, not the assumption that I + tX lies in
the group. Only eventual finiteness of the determinant image is used. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_det_trace (γ : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ)
    (base : γ 0 = 1)
    (velocity : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (γ t - γ 0))
      (𝓝[≠] (0 : ℝ)) (𝓝 X))
    (S : Set ℂ) (finite : S.Finite)
    (image : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (γ t).det ∈ S) :
    X.trace = 0 := by
  let B := fun t : ℝ => (t : ℂ)⁻¹ • (γ t - γ 0)
  let F := fun t : ℝ => detSlope (B t) (t : ℂ)
  have hz : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0)
  have hF : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 X.trace) := by
    have at_zero : detSlope X 0 = X.trace := by simp [detSlope]
    have hc := (continuous_detSlope.tendsto (X, (0 : ℂ))).comp
      (velocity.prodMk_nhds hz)
    change Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 (detSlope X 0)) at hc
    rw [at_zero] at hc
    exact hc
  have nz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 :=
    eventually_mem_nhdsWithin (s := ({(0 : ℝ)} : Set ℝ)ᶜ)
  have identity (t : ℝ) (ht : t ≠ 0) : (γ t).det = 1 + F t * (t : ℂ) := by
    have he : 1 + (t : ℂ) • B t = γ t := by
      unfold B
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_smul,
        base, add_comm, sub_add_cancel]
    exact (congrArg Matrix.det he.symm).trans (det_expansion (B t) (t : ℂ))
  have hd : Tendsto (fun t : ℝ => (γ t).det) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have raw : Tendsto (fun t : ℝ => 1 + F t * (t : ℂ)) (𝓝[≠] (0 : ℝ))
        (𝓝 ((1 : ℂ) + X.trace * 0)) := tendsto_const_nhds.add (hF.mul hz)
    rw [mul_zero, add_zero] at raw
    exact raw.congr' (nz.mono (fun t ht => (identity t ht).symm))
  let bad : Set ℂ := {z | z ∈ S ∧ z ≠ 1}
  have small : bad.Finite := finite.subset (fun _ h => h.1)
  have clear : ∀ᶠ z in 𝓝 (1 : ℂ), z ∉ bad :=
    small.isClosed.isOpen_compl.mem_nhds (show (1 : ℂ) ∈ badᶜ from fun h => h.2 rfl)
  have van : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[≠] (0 : ℝ)] F := by
    refine (nz.and (image.and (hd.eventually clear))).mono ?_
    rintro t ⟨ht, hin, hout⟩
    have hdet : (γ t).det = 1 := by
      by_contra ne
      exact hout ⟨hin, ne⟩
    have zero : F t * (t : ℂ) = 0 :=
      add_left_cancel (((identity t ht).symm.trans hdet).trans (add_zero _).symm)
    exact ((mul_eq_zero.mp zero).resolve_right (Complex.ofReal_ne_zero.mpr ht)).symm
  exact tendsto_nhds_unique hF (tendsto_const_nhds.congr' van)

end Butson.SheetMeasure
end
