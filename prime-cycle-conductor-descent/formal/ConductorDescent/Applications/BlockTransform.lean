module

public import ConductorDescent.Applications.ChainBins
public import ConductorDescent.Applications.BlockParseval

/-!
# Transforming a single block product

Sum over time differences with character at the negative lag.
The second endpoint is the first time plus the lag, so this is
the product of the first transform and the conjugate of the second.
-/

public section

namespace ConductorDescent

open BinaryOverlap

/-- The complex coefficient at a particular powered label. -/
@[expose]
noncomputable def blockValue (A : CyclicTime 29 → ℂ) (L : ℕ) (z ω : ℂ) (j : ZMod 29) : ℂ :=
  partialSpectrum A (physicalBlock A L z) ω j

variable {ω : ℂ} {A : CyclicTime 29 → ℂ} {L : ℕ}

theorem edge_transform (hω : IsPrimitiveRoot ω 29) (u v : ℂ) (j : ZMod 29) :
    (∑ t : ZMod 29, edgeLag A L (u, v) (Multiplicative.ofAdd t) * χ ω (j * -t)) =
      blockValue A L u ω j * star (blockValue A L v ω j) := by
  rw [blockValue, blockValue, partial_product hω]
  simp only [edgeLag, ← Multiplicative.ofAdd.sum_comp, Finset.sum_mul]
  rw [Finset.sum_comm, physicalBlock, physicalBlock, labelBlock, labelBlock,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft, ← ofAdd_add, Prod.mk.injEq, Function.comp_apply,
    sub_add_cancel_left]
  by_cases h : A (Multiplicative.ofAdd x) ^ L = u
  · simp only [h, true_and, ite_true, ite_mul, zero_mul]
  simp only [h, false_and, ite_false, zero_mul, Finset.sum_const_zero]

theorem transform_cancellation (hω : IsPrimitiveRoot ω 29) (u v w : ℂ)
    (hc : ∀ t, edgeLag A L (u, v) t + edgeLag A L (v, w) t = 0) (j : ZMod 29) :
    blockValue A L u ω j * star (blockValue A L v ω j) +
      blockValue A L v ω j * star (blockValue A L w ω j) = 0 := by
  rw [← edge_transform hω, ← edge_transform hω, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun t _ => by rw [← add_mul, hc, zero_mul]

end ConductorDescent
