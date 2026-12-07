-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib

@[expose] public section

open scoped Topology
set_option autoImplicit false

/-!
# First-countability of the real matrix topology

Square real matrices carry the finite product topology. The instance
makes the neighborhood filter at each matrix countably generated,
as used in the continuity proof for the Voronoi Gaussian mass.
-/

noncomputable section

/-- The space of real `m × m` matrices (product topology) is first countable: it is (up to
definitional equality) the finite function space `Fin m → Fin m → ℝ`, where the generic Pi
first-countability instance applies. -/
instance instFirstCountableTopologyMatrix (m : ℕ) :
    FirstCountableTopology (Matrix (Fin m) (Fin m) ℝ) := by
  change FirstCountableTopology ((Fin m) → (Fin m) → ℝ)
  infer_instance
