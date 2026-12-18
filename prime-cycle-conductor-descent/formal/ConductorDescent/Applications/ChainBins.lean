module

public import ConductorDescent.Applications.BinCancellation
public import ConductorDescent.Applications.BlockBins

/-!
# Two products meeting at one label

If a ratio bin has exactly two edges on one row and none on
the other, then the lag sums of those two products cancel.
-/

public section

namespace ConductorDescent

/-- The contribution of a single ordered pair of labels at one lag. -/
@[expose]
noncomputable def edgeLag (A : CyclicTime 29 → ℂ) (L : ℕ) (p : ℂ × ℂ)
    (t : CyclicTime 29) : ℂ :=
  ∑ x, if (A x ^ L, A (x * t) ^ L) = p then A x * star (A (x * t)) else 0

variable {a L : ℕ} {A B : CyclicTime 29 → ℂ} {z : ℂ} {p q : ℂ × ℂ}

private theorem edge_sum (hpq : p ≠ q) (ha : blockBin A L z = {p, q}) (t : CyclicTime 29) :
    binLag A L z t = edgeLag A L p t + edgeLag A L q t := by
  rw [binLag, edgeLag, edgeLag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [edge_iff, ha, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> grind

theorem edge_cancellation (hp : (A, B) ∈ legendrePairs (5 ^ a) (CyclicTime 29))
    (hl : 5 ∣ L) (hz : z ≠ 1) (hpq : p ≠ q)
    (ha : blockBin A L z = {p, q}) (hb : blockBin B L z = ∅) (t : CyclicTime 29) :
    edgeLag A L p t + edgeLag A L q t = 0 := by
  have h := bin_lag_vanish hp hl hz t
  rw [edge_sum hpq ha] at h
  simpa only [binLag, edge_iff, hb, Finset.notMem_empty, ite_false,
    Finset.sum_const_zero, add_zero] using h

end ConductorDescent
