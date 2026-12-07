-- Modified for the Hadamard counting supplement. Use the shared discreteness lemma for sublattices.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import ChallengeDeps
public import Submission.Determinant
public import Submission.Commons.Lattice.Discrete.discreteTopology_of_le

@[expose] public section

open ReverseMinkowski
open Module Real Matrix

set_option autoImplicit false

namespace Submission

namespace LatticeBasics

variable {n : ℕ}
local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- Under the hypothesis that every sublattice has determinant ≥ 1, every nonzero lattice
vector has norm ≥ 1 (equivalently λ₁(ℒ) ≥ 1). -/
lemma norm_ge_one_of_all_subdet {ℒ : Submodule ℤ ℝⁿ} [DiscreteTopology ℒ]
    (h : ∀ ℒ' (_hℒℒ' : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], determinant ℒ' ≥ 1)
    (v : ℒ) (hv : v ≠ 0) : 1 ≤ ‖(v : ℝⁿ)‖ := by
  let S : Submodule ℤ ℝⁿ := Submodule.span ℤ ({(v : ℝⁿ)} : Set ℝⁿ)
  have hSle : S ≤ ℒ := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simp [hx]
  let : DiscreteTopology S := Commons.Lattice.Discrete.discreteTopology_of_le hSle
  have hdet : determinant S ≥ 1 := h S hSle
  have hvS : (v : ℝⁿ) ∈ S := by
    exact Submodule.subset_span (by simp)
  have hv' : (v : ℝⁿ) ≠ 0 := by
    intro h
    apply hv
    exact Subtype.ext h
  have hdetv : determinant S = ‖(v : ℝⁿ)‖ := by
    exact Submission.Determinant.det_eq_norm_of_generator S hvS hv' rfl
  linarith


end LatticeBasics
end Submission
