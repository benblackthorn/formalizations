module

public import BHT4OrderedProjection

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.Equiv.Basic

public section

/- Both the parameter of the ambient map and its target are the full
   real matrix space, with the same operator norm. The local subgroup
   coordinates are exactly the subspace axes H in this parameter. -/
namespace BHT4Block.Physical

open Filter
open NormedSpace (exp exp_zero)
open scoped Topology Matrix.Norms.Operator

private theorem drop_left {H : Subgroup Full} {A B : Space}
    (ha : A ∈ carrier H) (hab : A * B ∈ carrier H) : B ∈ carrier H := by
  obtain ⟨x,hx,rfl⟩ := ha
  have inv : view (x⁻¹) ∈ carrier H := ⟨x⁻¹,H.inv_mem hx,rfl⟩
  have e : view (x⁻¹) * view x = 1 := congrArg view (inv_mul_cancel x)
  have p := mul_mem H _ inv _ hab
  rw [← mul_assoc, e, one_mul] at p
  exact p

theorem axis_product (H : Subgroup Full) (hc : IsClosed (carrier H)) :
    ∃ f : Space → Space, f 0 = 1 ∧
      HasStrictFDerivAt f (ContinuousLinearMap.id ℝ Space) 0 ∧
      (∀ x ∈ axes H, f x ∈ carrier H) ∧
      (∀ᶠ x in 𝓝 (0 : Space), f x ∈ carrier H ↔ x ∈ axes H) := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  obtain ⟨M,split⟩ := Submodule.exists_isCompl (axes H)
  obtain ⟨p,A,start,hit,dp,proj⟩ := ordered_projection H M split
  let B : Space →L[ℝ] Space :=
    LinearMap.toContinuousLinearMap (M.projection (axes H) split.symm)
  have Bmem (x : Space) : B x ∈ M :=
    Submodule.projection_apply_mem split.symm x
  have Bzero (x : Space) : B x = 0 ↔ x ∈ axes H :=
    Submodule.projection_apply_eq_zero_iff split.symm (x := x)
  have apart (V : Space) (hm : V ∈ M) (hv : direction H V) : V = 0 := by
    have hl : V ∈ axes H :=
      Submodule.subset_span (R := ℝ) (s := {X : Space | direction H X}) hv
    have l := Submodule.projection_apply_of_mem_left split hl
    have r := (Submodule.projection_apply_eq_zero_iff split (x := V)).mpr hm
    exact l.symm.trans r
  have eq : A + B = ContinuousLinearMap.id ℝ Space := by
    apply ContinuousLinearMap.ext
    intro x
    change A x + B x = x
    rw [proj]
    exact Submodule.projection_add_projection_eq_self split x
  let f : Space → Space := fun x => p x * exp (B x)
  have prod : HasStrictFDerivAt f (A + B) 0 := by
    have e : exp (B 0) = 1 := by rw [map_zero, exp_zero]
    exact strict_mul_one (g := fun x => exp (B x)) start e dp (strict_exp_linear B)
  rw [eq] at prod
  have on_axis (x : Space) (hx : x ∈ axes H) : f x ∈ carrier H := by
    change p x * exp (B x) ∈ carrier H
    rw [(Bzero x).mpr hx, exp_zero, mul_one]
    exact hit x
  refine ⟨f,?_,prod,on_axis,?_⟩
  · change p 0 * exp (B 0) = 1
    rw [start, map_zero, exp_zero, one_mul]
  · have near : Tendsto B (𝓝 (0 : Space)) (𝓝 0) := by
      simpa only [map_zero] using B.continuous.tendsto (0 : Space)
    refine (near.eventually (noSmallComplement H hc M apart)).mono ?_
    intro x h
    exact ⟨fun hx => (Bzero x).mp (h (Bmem x) (drop_left (B := exp (B x)) (hit x) hx)), on_axis x⟩

/-- Ambient coordinates whose restriction to tangent directions describes the subgroup locally. -/
structure Ambient (H : Subgroup Full) where
  /-- Matrix parametrization centered at the identity. -/
  param : Space → Space
  /-- Inverse coordinates centered at zero. -/
  coord : Space → Space
  /-- The origin parametrizes the identity. -/
  zero : param 0 = 1
  /-- The identity has coordinate zero. -/
  one : coord 1 = 0
  /-- Strict derivative of the parametrization at zero is the identity. -/
  dparam : HasStrictFDerivAt param (ContinuousLinearMap.id ℝ Space) 0
  /-- Strict derivative of the coordinates at the identity is the identity map. -/
  dcoord : HasStrictFDerivAt coord (ContinuousLinearMap.id ℝ Space) 1
  /-- Taking coordinates inverts the parametrization near zero. -/
  left : ∀ᶠ x in 𝓝 (0 : Space), coord (param x) = x
  /-- The parametrization recovers every matrix sufficiently close to the identity. -/
  right : ∀ᶠ U in 𝓝 (1 : Space), param (coord U) = U
  /-- Infinitesimal directions parametrize matrices in the subgroup. -/
  lands : ∀ x ∈ axes H, param x ∈ carrier H
  /-- Near zero the preimage of the subgroup consists exactly of its infinitesimal directions. -/
  slice : ∀ᶠ x in 𝓝 (0 : Space), param x ∈ carrier H ↔ x ∈ axes H

theorem ambient_exists (H : Subgroup Full) (hc : IsClosed (carrier H)) :
    Nonempty (Ambient H) := by
  obtain ⟨f,start,df,in_axis,slice⟩ := axis_product H hc
  let e : Space ≃L[ℝ] Space := ContinuousLinearEquiv.refl ℝ Space
  have d : HasStrictFDerivAt f (e : Space →L[ℝ] Space) 0 := by
    simpa only [e, ContinuousLinearEquiv.coe_refl] using df
  let g := d.localInverse f e 0
  have at_base : g (f 0) = 0 := d.localInverse_apply_image
  have dg : HasStrictFDerivAt g (e.symm : Space →L[ℝ] Space) (f 0) := d.to_localInverse
  have left : ∀ᶠ x in 𝓝 (0 : Space), g (f x) = x := d.eventually_left_inverse
  have right : ∀ᶠ U in 𝓝 (f 0), f (g U) = U := d.eventually_right_inverse
  rw [start] at at_base dg right
  have dg' : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ Space) 1 := by
    simpa only [e, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl] using dg
  exact ⟨⟨f,g,start,at_base,df,dg',left,right,in_axis,slice⟩⟩

theorem Ambient.detect {H : Subgroup Full} (P : Ambient H) :
    ∀ᶠ U in 𝓝 (1 : Space), P.coord U ∈ axes H ↔ U ∈ carrier H := by
  have near : Tendsto P.coord (𝓝 (1 : Space)) (𝓝 0) := by
    simpa only [P.one] using P.dcoord.continuousAt.tendsto
  refine ((near.eventually P.slice).and P.right).mono ?_
  intro U h
  have inside := h.1
  rw [h.2] at inside
  exact inside.symm

end BHT4Block.Physical
