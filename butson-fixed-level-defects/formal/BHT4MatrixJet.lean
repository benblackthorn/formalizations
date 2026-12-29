module

public import BHT4TangentPatch
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

public section

/- Local real derivatives of the actual full matrices. Neither the
   ambient matrix algebra nor all of its elements are a group. -/
namespace BHT4Block.Physical

open Filter
open BHP3Rect (Site)
open scoped Topology

theorem flat_injective : Function.Injective flat := by
  intro U V h
  exact Matrix.ext fun i j => congrFun (congrFun h i) j

theorem unitary_eq {H : Subgroup Full} {A : Space} (a : A ∈ carrier H) :
    A*A.conjTranspose = 1 := by
  obtain ⟨x,_,rfl⟩ := a
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp x.property

theorem adjoint_mem {H : Subgroup Full} {A : Space} (a : A ∈ carrier H) :
    A.conjTranspose ∈ carrier H := by
  have r : A⁻¹ = A.conjTranspose := by
    apply Matrix.inv_eq_right_inv
    exact unitary_eq a
  rw [← r]
  exact inv_mem H _ a

/-- Derivative at zero expressed in the space of matrix entries. -/
@[expose] def Jet (x : ℝ → Space) (X : Space) : Prop :=
  HasDerivAt (fun t => flat (x t)) (flat X) 0

namespace Jet

variable {x y : ℝ → Space} {X Y : Space}

theorem entry (hx : Jet x X) (i j : Site) :
    HasDerivAt (fun t => x t i j) (X i j) 0 := by
  unfold Jet at hx
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hx i) j

theorem constant (U : Space) : Jet (fun _ => U) 0 := by
  change HasDerivAt (fun _ : ℝ => flat U) (0 : Entries) 0
  apply hasDerivAt_const

theorem adjoint (hx : Jet x X) :
    Jet (fun t => (x t).conjTranspose) X.conjTranspose := by
  unfold Jet
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact (hx.entry j i).star

theorem product (hx : Jet x X) (hy : Jet y Y) :
    Jet (fun t => x t * y t) (X * y 0 + x 0 * Y) := by
  unfold Jet
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun t => (x t * y t) i j)
    ((X * y 0) i j + (x 0 * Y) i j) 0
  simp only [Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (k : Site) (t : ℝ) => x t i k * y t k j)
    (A' := fun k => X i k * y 0 k j + x 0 i k * Y k j) ?_
  intro k _
  exact (hx.entry i k).mul (hy.entry k j)

theorem skew {H : Subgroup Full} (hx : Jet x X) (b : x 0 = 1)
    (m : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ carrier H) : X.conjTranspose = -X := by
  have prod := hx.product hx.adjoint
  have same : (fun t => flat (x t * (x t).conjTranspose)) =ᶠ[𝓝 0]
      (fun _ => flat 1) := m.mono fun _ h => congrArg flat (unitary_eq h)
  have base := constant (1 : Space)
  unfold Jet at prod base
  have e := flat_injective (prod.unique (base.congr_of_eventuallyEq same))
  rw [b, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at e
  calc
    X.conjTranspose = -X + (X + X.conjTranspose) := by
      rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -X := by rw [e, add_zero]

theorem conjugate (hy : Jet y Y) (A : Space) :
    Jet (fun s => A * y s * A.conjTranspose) (A * Y * A.conjTranspose) := by
  simpa only [zero_mul, mul_zero, zero_add, add_zero] using
    ((constant A).product hy).product (constant A.conjTranspose)

theorem bracket {H : Subgroup Full} (hx : Jet x X) (b : x 0 = 1)
    (m : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ carrier H) (Y : Space) :
    Jet (fun t => x t * Y * (x t).conjTranspose) (X*Y - Y*X) := by
  simpa only [b, Matrix.conjTranspose_one, mul_zero, add_zero, one_mul, mul_one,
    hx.skew b m, mul_neg, sub_eq_add_neg] using (hx.product (constant Y)).product hx.adjoint

end Jet
end BHT4Block.Physical
