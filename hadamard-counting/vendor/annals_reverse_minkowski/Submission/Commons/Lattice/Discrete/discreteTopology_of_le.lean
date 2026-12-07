-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Commons.Lattice.Discrete

/-- An integer submodule of a discrete integer submodule of Euclidean space is discrete.
It inherits the discrete topology of the larger submodule. -/
lemma discreteTopology_of_le {n : ℕ} {ℒ ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hle : ℒ' ≤ ℒ) [DiscreteTopology ℒ] :
    DiscreteTopology ℒ' := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := ℒ
  let t : Set (EuclideanSpace ℝ (Fin n)) := ℒ'
  have hts : t ⊆ s := hle
  have hDs : DiscreteTopology s := by
    change DiscreteTopology ℒ
    infer_instance
  exact DiscreteTopology.of_subset (s := s) (t := t) hDs hts

end Commons.Lattice.Discrete
