/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

/-! # Gauge bounds and membership in positive dilates -/

@[expose] public section

namespace Commons.Geometry.Convex

open Set Filter
open scoped Pointwise Topology

/-- For a compact convex set `K` with `0` in its interior, and `t > 0`, membership in the
scaled set `t • K` is equivalent to the gauge bound `gauge K y ≤ t`. -/
theorem gauge_le_iff_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {y : E} {t : ℝ} (ht : 0 < t) :
    gauge K y ≤ t ↔ y ∈ t • K := by
  have hKnhds : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hcl : closure K = K := hKc.isClosed.closure_eq
  have h1 : gauge K y ≤ t ↔ gauge K (t⁻¹ • y) ≤ 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]
  rw [h1, gauge_le_one_iff_mem_closure hK hKnhds, hcl]
  exact (Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne' K y).symm


end Commons.Geometry.Convex
