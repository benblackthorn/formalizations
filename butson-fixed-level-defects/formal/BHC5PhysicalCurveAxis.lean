module

public import BHC5CurveOrdered
public import BHT4TowerProfiles

import BHT4AmbientInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin

public section

/- curve_axis_set works on the subgroup image. It requires no separate
   identification of norms or germs. -/
open Filter
open scoped Topology Matrix.Norms.Operator

namespace BHT4Block.Physical

theorem curve_axis_set (H : Subgroup Full) (hc : IsClosed (carrier H)) :
    Butson.TensorScale.Curve.velocities (carrier H) = (axes H : Set Space) := by
  obtain ⟨P⟩ := ambient_exists H hc
  apply Set.ext
  intro X
  constructor
  · rintro ⟨γ, h0, inside, dγ⟩
    have dc : HasDerivAt (fun t => P.coord (γ t)) X 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 P.dcoord.hasFDerivAt dγ h0.symm
    have near : Tendsto γ (𝓝 0) (𝓝 1) := by
      simpa only [h0] using! dγ.continuousAt.tendsto
    have here : ∀ᶠ t in 𝓝 (0 : ℝ), P.coord (γ t) ∈ axes H :=
      (inside.and (near.eventually P.detect)).mono (fun _ ht => ht.2.mpr ht.1)
    let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
    apply (axes H).isClosed_of_finiteDimensional.mem_of_tendsto dc.tendsto_slope_zero
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds here).mono ?_
    intro t ht
    change t⁻¹ • (P.coord (γ (0 + t)) - P.coord (γ 0)) ∈ axes H
    rw [zero_add, h0, P.one, sub_zero]
    exact (axes H).smul_mem _ ht
  · intro hX
    refine ⟨fun t => P.param (t • X), ?_,
      Eventually.of_forall (fun t => P.lands _ ((axes H).smul_mem t hX)), ?_⟩
    · simp only [zero_smul, P.zero]
    have line : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const X
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 P.dparam.hasFDerivAt line (zero_smul ℝ X).symm

end BHT4Block.Physical

namespace Butson.SheetMeasure.CurveOrdered

open BHT4Block.Physical

theorem physical_size (H : Subgroup Full) (hc : IsClosed (carrier H)) :
    directSize H = BHT4Block.Physical.dimension H := by
  unfold directSize Butson.TensorScale.Curve.dimension BHT4Block.Physical.dimension
  rw [curve_axis_set H hc, Submodule.span_eq]

end Butson.SheetMeasure.CurveOrdered
