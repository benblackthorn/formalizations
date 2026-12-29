module

public import BHT4OrderedProjection
public import BHC5TraceQuadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section

/-! The actual tangent space, with its real Hilbert–Schmidt metric.
The matrix axis is the 100-element phase-coordinate set Site. Its
Hilbert–Schmidt square sums over Site × Site, not just the diagonal.
The derivative is measured in this metric, whereas the entry map to
the ambient matrix algebra uses its operator norm. -/

noncomputable section
open BHP3Rect BHT4Block.Physical
open scoped Matrix.Norms.Operator InnerProductSpace
namespace Butson.SheetMeasure.LocalVolume.Hilbert

/-- Euclidean space of complex matrix entries for the Hilbert–Schmidt norm. -/
abbrev ArraySpace := EuclideanSpace ℂ (Site × Site)

/-- Real inner product obtained by restriction of scalars on the complex entry space. -/
scoped instance realHS : InnerProductSpace ℝ ArraySpace :=
  InnerProductSpace.rclikeToReal ℂ ArraySpace

/-- Real-linear equivalence restoring the matrix from its vector of entries. -/
@[expose] def unpack : ArraySpace ≃ₗ[ℝ] Space where
  toFun x := Matrix.of fun i j => x (i,j)
  invFun A := WithLp.toLp 2 (fun p : Site × Site => A p.1 p.2)
  left_inv x := by rfl
  right_inv A := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

variable (H : Subgroup Full)

/-- This is a pullback of the REAL span, not the complex span. -/
def directions : Submodule ℝ ArraySpace := (axes H).comap unpack.toLinearMap

/-- Euclidean subspace modeling the subgroup directions. -/
abbrev Model := ↥(directions H)

theorem directions_iff (x : ArraySpace) :
    x ∈ directions H ↔ unpack x ∈ axes H := Iff.rfl

/-- Match the Euclidean model with the space of infinitesimal matrices. -/
def axial : Model H ≃ₗ[ℝ] ↥(axes H) where
  toFun x := ⟨unpack x.val, x.property⟩
  invFun a := ⟨unpack.symm a.val, (directions_iff H _).mpr (by
    rw [unpack.apply_symm_apply]
    exact a.property)⟩
  left_inv x := Subtype.ext (unpack.symm_apply_apply x.val)
  right_inv a := Subtype.ext (unpack.apply_symm_apply a.val)
  map_add' x y := Subtype.ext (map_add unpack x.val y.val)
  map_smul' a x := Subtype.ext (map_smul unpack a x.val)

theorem real_dimension : Module.finrank ℝ (Model H) = Module.finrank ℝ (axes H) :=
  (axial H).finrank_eq

/-- Closed bounded sets in the finite-dimensional local model are compact. -/
scoped instance modelProper : ProperSpace (Model H) := FiniteDimensional.proper ℝ _

/-- Continuous inclusion of model directions into the ambient matrix space. -/
def tangent : Model H →L[ℝ] Space :=
  (unpack.toLinearMap.comp (directions H).subtype).toContinuousLinearMap

/-- Orthogonally project a matrix of entries onto the Euclidean model of subgroup directions. -/
def read : Space →L[ℝ] Model H :=
  letI : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  (directions H).orthogonalProjectionOnto.comp unpack.symm.toLinearMap.toContinuousLinearMap

theorem split (v : Model H) : read H (tangent H v) = v := by
  change (directions H).orthogonalProjectionOnto (unpack.symm (unpack v.val)) = v
  rw [unpack.symm_apply_apply]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := directions H) v

theorem tangent_mem (v : Model H) : tangent H v ∈ axes H := v.property

theorem recover {X : Space} (h : X ∈ axes H) : tangent H (read H X) = X := by
  let v : Model H := (axial H).symm ⟨X,h⟩
  have e : tangent H v = X := unpack.apply_symm_apply X
  rw [← e, split]

theorem hs (v : Model H) : energy (tangent H v) = ‖v‖ ^ 2 := by
  change (∑ i : Site, ∑ j : Site, ‖v.val (i,j)‖ ^ 2) = ‖v.val‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq]
  exact (Fintype.sum_prod_type (fun i : Site × Site => ‖v.val i‖ ^ 2)).symm

theorem coefficient (v : Model H) :
    curvature (tangent H v) = (1 / 200 : ℝ) * ‖v‖ ^ 2 := by
  rw [curvature, hs, show Fintype.card Site = 100 by decide]
  norm_num; ring

end Butson.SheetMeasure.LocalVolume.Hilbert
end
