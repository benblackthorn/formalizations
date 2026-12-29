module

public import BHT1Axes
public import Mathlib.Analysis.Calculus.Deriv.Basic

import BHT1GenericAmbient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin

public section

/- On a closed image the axes are the actual velocities at the identity.
   This is not a statement about an unspecified external Lie model. -/
namespace Butson.TensorScale.Micro

open Filter
open scoped Topology Matrix.Norms.Operator

variable {G : Type*} [Group G] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "MX" => Matrix J J ℂ

/-- Velocity at the identity of a curve locally contained in the representation image. -/
@[expose] def velocity (A : G →* MX) (X : MX) : Prop :=
  ∃ γ : ℝ → MX, γ 0 = 1 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ carrier A) ∧ HasDerivAt γ X 0

omit [Nonempty J] in
theorem axes_iff_velocity (A : G →* MX) (closed : IsClosed (carrier A)) (X : MX) :
    X ∈ axes A ↔ velocity A X := by
  obtain ⟨P⟩ := ambient_exists A closed
  constructor
  · intro hX
    refine ⟨fun t => P.param (t • X), ?_,
      Eventually.of_forall (fun t => P.lands _ ((axes A).smul_mem t hX)), ?_⟩
    · simp only [zero_smul, P.zero]
    have line : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const X
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 P.dparam.hasFDerivAt line (zero_smul ℝ X).symm
  · rintro ⟨γ, h0, inside, dγ⟩
    have dc : HasDerivAt (fun t => P.coord (γ t)) X 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 P.dcoord.hasFDerivAt dγ h0.symm
    have near : Tendsto γ (𝓝 0) (𝓝 1) := by
      simpa only [h0] using! dγ.continuousAt.tendsto
    have here : ∀ᶠ t in 𝓝 (0 : ℝ), P.coord (γ t) ∈ axes A :=
      (inside.and (near.eventually P.detect)).mono (fun _ ht => ht.2.mpr ht.1)
    let : FiniteDimensional ℝ MX := FiniteDimensional.trans ℝ ℂ MX
    apply (axes A).isClosed_of_finiteDimensional.mem_of_tendsto dc.tendsto_slope_zero
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds here).mono ?_
    intro t ht
    change t⁻¹ • (P.coord (γ (0 + t)) - P.coord (γ 0)) ∈ axes A
    rw [zero_add, h0, P.one, sub_zero]
    exact (axes A).smul_mem _ ht

end Butson.TensorScale.Micro
