-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import ChallengeDeps
public import Submission.LatticeBasics
public import Submission.Voronoi

@[expose] public section

open Module Real Matrix
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace
set_option autoImplicit false

/-!
# Stable lattices

A discrete integer submodule is stable when its determinant is one
and every sublattice has determinant at least one. A stable lattice
has no nonzero vector of norm below one, so its Voronoi cell contains
the closed half-unit ball. A determinant-one sublattice of a stable
lattice is stable.
-/

namespace Submission.StableLattices

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "VC" => Submission.Voronoi.voronoi

/-- A stable lattice: determinant exactly `1`, and all sublattice determinants `≥ 1`. -/
def Stable (ℒ : Submodule ℤ E) [DiscreteTopology ℒ] : Prop :=
  ReverseMinkowski.determinant ℒ = 1 ∧
    ∀ ℒ' (_hle : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], ReverseMinkowski.determinant ℒ' ≥ 1

/-- The second half of the stability definition. -/
lemma all_subdet_ge_one_of_stable {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hSt : Stable ℒ) :
    ∀ ℒ' (_hle : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], ReverseMinkowski.determinant ℒ' ≥ 1 := by
  exact hSt.2

/-- Stable lattices have determinant exactly one. -/
lemma det_eq_one_of_stable {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hSt : Stable ℒ) : ReverseMinkowski.determinant ℒ = 1 := hSt.1

/-- Every nonzero vector of a stable lattice has norm at least one (`λ₁ ≥ 1`). -/
lemma norm_ge_one_of_stable {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hSt : Stable ℒ) (v : ℒ) (hv : v ≠ 0) : 1 ≤ ‖(v : E)‖ := by
  exact Submission.LatticeBasics.norm_ge_one_of_all_subdet (ℒ := ℒ) hSt.2 v hv

/-- The Voronoi cell of a stable lattice contains the closed ball of radius `1/2`
centered at zero. -/
lemma half_ball_subset_voronoi_of_stable {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hSt : Stable ℒ) :
    Metric.closedBall (0 : E) (1 / 2) ⊆ VC ℒ := by
  exact Submission.Voronoi.one_half_ball_subset_voronoi_of_min_norm (ℒ := ℒ)
    (fun v hv => norm_ge_one_of_stable hSt v hv)

/-!
For a full-rank lattice at positive scale `s`, Voronoi-cell Gaussian mass at least
`2/3` implies that the lattice Gaussian sum at scale `s` is at most `3/2`.
See `Submission.VoronoiMeasure.rho_le_three_halves_of_gamma_ge`.
-/




/-- A det-one sublattice of a stable lattice is stable (every sublattice of it is a
sublattice of the stable host). -/
lemma stable_of_det_one_le {ℒ ℒ' : Submodule ℤ E} [DiscreteTopology ℒ] [DiscreteTopology ℒ']
    (hSt : Submission.StableLattices.Stable ℒ) (hle : ℒ' ≤ ℒ)
    (hdet : ReverseMinkowski.determinant ℒ' = 1) : Submission.StableLattices.Stable ℒ' := by
  constructor
  · exact hdet
  · intro M hMle hDTM
    have : DiscreteTopology M := hDTM
    have hMleL : M ≤ ℒ := le_trans hMle hle
    exact Submission.StableLattices.all_subdet_ge_one_of_stable hSt M hMleL

end Submission.StableLattices
