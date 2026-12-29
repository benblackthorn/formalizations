module

public import BHT1Axes
public import BHC5TraceQuadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Fintype.BigOperators

public section

/- Keep the submultiplicative matrix norm for the ambient inverse.
   Change only the norm on the parameter by a real linear flattening. -/
namespace Butson.TensorScale.Micro

open scoped Matrix.Norms.Operator
open Butson.SheetMeasure (energy)

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {G : Type*} [Group G]
local notation "MX" => Matrix J J ℂ
local notation "HS" => EuclideanSpace ℂ (J × J)

/-- List the matrix entries as a vector with the Hilbert–Schmidt norm. -/
noncomputable def flatten (X : MX) : HS := WithLp.toLp 2 (fun p => X p.1 p.2)
/-- Restore a matrix from its Hilbert–Schmidt coordinates. -/
@[expose] noncomputable def square (v : HS) : MX := Matrix.of fun i j => v (i,j)

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem square_flatten (X : MX) : square (flatten X) = X := by
  apply Matrix.ext
  intro i j
  rfl

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem flatten_square (v : HS) : flatten (square v) = v := by
  change WithLp.toLp 2 (WithLp.ofLp v) = v
  exact WithLp.toLp_ofLp 2 v

/-- Infinitesimal directions of the image in Euclidean coordinates. -/
@[expose] noncomputable def hsAxes (H : G →* MX) : Submodule ℝ HS where
  carrier := {v | square v ∈ axes H}
  zero_mem' := (axes H).zero_mem
  add_mem' := by
    intro x y hx hy
    exact (axes H).add_mem (show square x ∈ axes H from hx) (show square y ∈ axes H from hy)
  smul_mem' := by
    intro r x hx
    exact (axes H).smul_mem r (show square x ∈ axes H from hx)

omit [Nonempty J] in
theorem hs_retract (H : G →* MX) [FiniteDimensional ℝ (hsAxes H)] :
    ∃ (I : (hsAxes H) →L[ℝ] MX) (p : MX →L[ℝ] (hsAxes H)),
      (∀ x, I x ∈ axes H) ∧ (∀ x, p (I x) = x) ∧
      (∀ x ∈ axes H, I (p x) = x) ∧ (∀ v, energy (I v) = ‖v‖^2) := by
  let : FiniteDimensional ℝ MX := FiniteDimensional.trans ℝ ℂ MX
  obtain ⟨M,s⟩ := Submodule.exists_isCompl (axes H)
  let Q := (axes H).projection M s
  let i : (hsAxes H) →ₗ[ℝ] MX :=
    { toFun := fun x => square x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm (X : MX) : flatten (Q X) ∈ hsAxes H := by
    change square (flatten (Q X)) ∈ axes H
    rw [square_flatten]
    exact Submodule.projection_apply_mem s X
  let q : MX →ₗ[ℝ] (hsAxes H) :=
    { toFun := fun X => ⟨flatten (Q X),hm X⟩
      map_add' := by
        intro X Y
        apply Subtype.ext
        change flatten (Q (X+Y)) = flatten (Q X) + flatten (Q Y)
        rw [map_add]; rfl
      map_smul' := by
        intro r X
        apply Subtype.ext
        change flatten (Q (r • X)) = r • flatten (Q X)
        rw [map_smul]; rfl }
  refine ⟨LinearMap.toContinuousLinearMap i,LinearMap.toContinuousLinearMap q,
    fun x => x.property,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change flatten (Q (square x.val)) = x.val
    have eq : Q (square x.val) = square x.val :=
      Submodule.projection_apply_of_mem_left s x.property
    rw [eq,flatten_square]
  · intro X hx
    change square (flatten (Q X)) = X
    rw [square_flatten]
    exact Submodule.projection_apply_of_mem_left s hx
  · intro x
    change (∑ i, ∑ j, ‖x.val (i,j)‖ ^ 2) = ‖x.val‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]

end Butson.TensorScale.Micro
