module

public import BHT4PhysicalGroup
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section

/- A local Euclidean chart at the identity, with the inverse coordinates
   differentiated via an ambient extension. Existence of this chart on a
   given closed subgroup is not presumed by any group-construction file. -/
namespace BHT4Block.Physical

open Filter
open BHP3Rect (Site)
open scoped Topology

/-- Complex entries of a phase operator as a two-variable function. -/
abbrev Entries := Site → Site → ℂ

/-- Regard a matrix as its function of two indices. -/
@[expose] def flat (M : Space) : Entries := fun i j => M i j

/-- Differentiable inverse coordinates near the identity of the given matrix set. -/
structure Patch (K : Set Space) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Ambient entry coordinates taking values in the tangent model. -/
  coord : Entries → V
  /-- Parametrization of the matrix set by model vectors near zero. -/
  param : V → Entries
  /-- Linearization of the coordinate map at the identity. -/
  read : Entries →L[ℝ] V
  /-- Linearization of the parametrization at zero. -/
  write : V →L[ℝ] Entries
  /-- The identity is assigned the zero parameter. -/
  at_one : coord (flat 1) = 0
  /-- The zero parameter gives the identity. -/
  at_zero : param 0 = flat 1
  /-- The coordinate differential realizes the stated linear map. -/
  dcoord : HasFDerivAt coord read (flat 1)
  /-- The parametrization differential realizes the stated linear map. -/
  dparam : HasFDerivAt param write 0
  /-- Small parameters yield entries of matrices in the set. -/
  lands : ∀ᶠ v in 𝓝 (0 : V), param v ∈ flat '' K
  /-- Reading back small parameters returns the original vectors. -/
  left : coord ∘ param =ᶠ[𝓝 (0 : V)] id
  /-- Matrices in the set near the identity are recovered from their coordinates. -/
  right : ∀ᶠ x in 𝓝 (flat 1), x ∈ flat '' K → param (coord x) = x

namespace Patch

variable {K : Set Space} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (P : Patch K V)

/-- Matrix of the infinitesimal displacement corresponding to a model vector. -/
@[expose] noncomputable def push (v : V) : Space := Matrix.of (P.write v)

theorem fixes {γ : ℝ → Space} {X : Space} (base : γ 0 = 1)
    (inside : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ K)
    (df : HasDerivAt (fun t => flat (γ t)) (flat X) 0) :
    P.write (P.read (flat X)) = flat X := by
  let f : ℝ → Entries := fun t => flat (γ t)
  change HasDerivAt f (flat X) 0 at df
  have start : f 0 = flat 1 := congrArg flat base
  have first := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) P.dcoord df start.symm
  have second : (0 : V) = (P.coord ∘ f) 0 := by
    change 0 = P.coord (f 0)
    rw [start, P.at_one]
  have chain := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) P.dparam first second
  have near : Tendsto f (𝓝 0) (𝓝 (flat 1)) := by
    rw [← start]
    exact df.continuousAt
  have localEq : P.param ∘ (P.coord ∘ f) =ᶠ[𝓝 0] f :=
    ((near.eventually P.right).and inside).mono fun t h => h.1 ⟨γ t,h.2,rfl⟩
  exact chain.unique (df.congr_of_eventuallyEq localEq)

end Patch

end BHT4Block.Physical
