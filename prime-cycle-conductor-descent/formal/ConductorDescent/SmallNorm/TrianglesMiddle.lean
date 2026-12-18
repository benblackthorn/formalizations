module

public import ConductorDescent.SmallNorm.PartitionParity

/-!
# The middle offsets for fifteenth-root marks

Check all partitions with two free triangles. Exchanging the free
blocks leaves the bag unchanged, so the first offset is at most
the second. Each check uses the twelve packed parity tests before
looking up a crossing value or testing any cyclic order.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

theorem triangles_middle : ∀ (x : Fin 12) (y : Fin 36), 12 + x.val ≤ y.val →
    Screened true (triangles ⟨12 + x.val, by omega⟩ y) := by
  intro x
  fin_cases x <;> unfold Screened RightTest <;> decide +kernel

end ConductorDescent.SmallNorm.Time.Ten
