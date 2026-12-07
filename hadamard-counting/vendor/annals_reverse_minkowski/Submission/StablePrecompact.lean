-- Modified for the Hadamard counting supplement to use direct proof imports.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.StableLattices
public import Submission.Poisson
public import Submission.MainStable

@[expose] public section

open Module Real
open scoped Real BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Covolume and shortest vectors of stable lattices

A stable full-rank lattice has covolume one, and each nonzero vector
has norm at least one. These are the hypotheses of
`Commons.Lattice.Minkowski.bounded_basis_covolume_one`.
-/

namespace Submission.StablePrecompact

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "VC" => Submission.Voronoi.voronoi

/-- A stable lattice has covolume one and all its nonzero vectors have norm at least one. -/
lemma stable_meets_covolume_one_lambda_ge_one (ℒ : Submodule ℤ E) [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) (hSt : Submission.StableLattices.Stable ℒ) :
    ZLattice.covolume ℒ = 1 ∧ ∀ v : ℒ, v ≠ 0 → 1 ≤ ‖(v : E)‖ := by
  classical
  constructor
  · rw [Submission.Poisson.covolume_eq_determinant (ℒ := ℒ) hℒ]
    exact Submission.StableLattices.det_eq_one_of_stable hSt
  · intro v hv
    exact Submission.StableLattices.norm_ge_one_of_stable hSt v hv


lemma stable_covolume_one_norm_ge_one_of_rank_eq {m : ℕ} (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology ℒ] (hfin : Module.finrank ℤ ℒ = m)
    (hSt : Submission.StableLattices.Stable ℒ) :
    ZLattice.covolume ℒ = 1 ∧ ∀ v : ℒ, v ≠ 0 → 1 ≤ ‖(v : EuclideanSpace ℝ (Fin m))‖ := by
  have hℒ : IsZLattice ℝ ℒ := Submission.MainStable.isZLattice_of_finrank (n := m) ℒ hfin
  exact stable_meets_covolume_one_lambda_ge_one (n := m) ℒ hℒ hSt


end Submission.StablePrecompact
