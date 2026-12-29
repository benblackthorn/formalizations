module

public import BHT1Axes

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

/- Both the parameter of the ambient map and its target are the full
   real matrix space, with the same operator norm. The local subgroup
   coordinates are exactly the subspace axes H in this parameter. -/
namespace Butson.TensorScale.Micro

open Filter
open NormedSpace (exp exp_zero)
open scoped Topology Matrix.Norms.Operator

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {G : Type*} [Group G]
local notation "MX" => Matrix J J ℂ

omit [Nonempty J] in
private theorem drop_left {H : G →* MX} {A B : MX}
    (ha : A ∈ carrier H) (hab : A * B ∈ carrier H) : B ∈ carrier H := by
  obtain ⟨x,rfl⟩ := ha
  have inv : H (x⁻¹) ∈ carrier H := ⟨x⁻¹,rfl⟩
  have e : H (x⁻¹) * H x = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have p := mul_mem H _ inv _ hab
  rw [← mul_assoc, e, one_mul] at p
  exact p

omit [Nonempty J] in
theorem axis_product (H : G →* MX) (hc : IsClosed (carrier H)) :
    ∃ f : MX → MX, f 0 = 1 ∧
      HasStrictFDerivAt f (ContinuousLinearMap.id ℝ MX) 0 ∧
      (∀ x ∈ axes H, f x ∈ carrier H) ∧
      (∀ᶠ x in 𝓝 (0 : MX), f x ∈ carrier H ↔ x ∈ axes H) := by
  let : FiniteDimensional ℝ MX := FiniteDimensional.trans ℝ ℂ MX
  obtain ⟨M,split⟩ := Submodule.exists_isCompl (axes H)
  obtain ⟨p,A,start,hit,dp,proj⟩ := ordered_projection H M split
  let B : MX →L[ℝ] MX :=
    LinearMap.toContinuousLinearMap (M.projection (axes H) split.symm)
  have Bmem (x : MX) : B x ∈ M :=
    Submodule.projection_apply_mem split.symm x
  have Bzero (x : MX) : B x = 0 ↔ x ∈ axes H :=
    Submodule.projection_apply_eq_zero_iff split.symm (x := x)
  have apart (V : MX) (hm : V ∈ M) (hv : direction H V) : V = 0 := by
    have hl : V ∈ axes H :=
      Submodule.subset_span (R := ℝ) (s := {X : MX | direction H X}) hv
    have l := Submodule.projection_apply_of_mem_left split hl
    have r := (Submodule.projection_apply_eq_zero_iff split (x := V)).mpr hm
    exact l.symm.trans r
  have eq : A + B = ContinuousLinearMap.id ℝ MX := by
    apply ContinuousLinearMap.ext
    intro x
    change A x + B x = x
    rw [proj]
    exact Submodule.projection_add_projection_eq_self split x
  let f : MX → MX := fun x => p x * exp (B x)
  have prod : HasStrictFDerivAt f (A + B) 0 := by
    have e : exp (B 0) = 1 := by rw [map_zero, exp_zero]
    exact strict_mul_one (g := fun x => exp (B x)) start e dp (strict_exp_linear B)
  rw [eq] at prod
  have on_axis (x : MX) (hx : x ∈ axes H) : f x ∈ carrier H := by
    change p x * exp (B x) ∈ carrier H
    rw [(Bzero x).mpr hx, exp_zero, mul_one]
    exact hit x
  refine ⟨f,?_,prod,on_axis,?_⟩
  · change p 0 * exp (B 0) = 1
    rw [start, map_zero, exp_zero, one_mul]
  · have near : Tendsto B (𝓝 (0 : MX)) (𝓝 0) := by
      simpa only [map_zero] using B.continuous.tendsto (0 : MX)
    refine (near.eventually (noSmallComplement H hc M apart)).mono ?_
    intro x h
    exact ⟨fun hx => (Bzero x).mp (h (Bmem x) (drop_left (B := exp (B x)) (hit x) hx)), on_axis x⟩

/-- Local inverse coordinates identifying a matrix subgroup with its infinitesimal directions. -/
structure Ambient (H : G →* MX) where
  /-- Ambient parametrization taking zero to the identity. -/
  param : MX → MX
  /-- Matrix coordinates centered at the identity. -/
  coord : MX → MX
  /-- The parameter origin represents the identity matrix. -/
  zero : param 0 = 1
  /-- The coordinate of the identity matrix is zero. -/
  one : coord 1 = 0
  /-- The parametrization has strict derivative the identity at zero. -/
  dparam : HasStrictFDerivAt param (ContinuousLinearMap.id ℝ MX) 0
  /-- The coordinate map has strict derivative the identity at the group identity. -/
  dcoord : HasStrictFDerivAt coord (ContinuousLinearMap.id ℝ MX) 1
  /-- Reading parameters recovers each point near zero. -/
  left : ∀ᶠ x in 𝓝 (0 : MX), coord (param x) = x
  /-- Reconstructing from coordinates recovers each matrix near the identity. -/
  right : ∀ᶠ U in 𝓝 (1 : MX), param (coord U) = U
  /-- All infinitesimal directions parametrize elements of the group image. -/
  lands : ∀ x ∈ axes H, param x ∈ carrier H
  /-- Near zero, exactly the infinitesimal directions parametrize the subgroup. -/
  slice : ∀ᶠ x in 𝓝 (0 : MX), param x ∈ carrier H ↔ x ∈ axes H

omit [Nonempty J] in
theorem ambient_exists (H : G →* MX) (hc : IsClosed (carrier H)) :
    Nonempty (Ambient H) := by
  obtain ⟨f,start,df,in_axis,slice⟩ := axis_product H hc
  let e : MX ≃L[ℝ] MX := ContinuousLinearEquiv.refl ℝ MX
  have d : HasStrictFDerivAt f (e : MX →L[ℝ] MX) 0 := by
    simpa only [e, ContinuousLinearEquiv.coe_refl] using df
  let g := d.localInverse f e 0
  have at_base : g (f 0) = 0 := d.localInverse_apply_image
  have dg : HasStrictFDerivAt g (e.symm : MX →L[ℝ] MX) (f 0) := d.to_localInverse
  have left : ∀ᶠ x in 𝓝 (0 : MX), g (f x) = x := d.eventually_left_inverse
  have right : ∀ᶠ U in 𝓝 (f 0), f (g U) = U := d.eventually_right_inverse
  rw [start] at at_base dg right
  have dg' : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ MX) 1 := by
    simpa only [e, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl] using dg
  exact ⟨⟨f,g,start,at_base,df,dg',left,right,in_axis,slice⟩⟩

omit [Nonempty J] in
theorem Ambient.detect {H : G →* MX} (P : Ambient H) :
    ∀ᶠ U in 𝓝 (1 : MX), P.coord U ∈ axes H ↔ U ∈ carrier H := by
  have near : Tendsto P.coord (𝓝 (1 : MX)) (𝓝 0) := by
    simpa only [P.one] using P.dcoord.continuousAt.tendsto
  refine ((near.eventually P.slice).and P.right).mono ?_
  intro U h
  have inside := h.1
  rw [h.2] at inside
  exact inside.symm

end Butson.TensorScale.Micro
