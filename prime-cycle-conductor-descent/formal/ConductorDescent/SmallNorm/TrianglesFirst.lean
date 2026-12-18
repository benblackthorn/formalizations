module

public import ConductorDescent.SmallNorm.PartitionParity

/-!
# The first offsets for fifteenth-root marks

Check all partitions with two free triangles. Exchanging the free
blocks leaves the bag unchanged, so the first offset is at most
the second. Each check uses the twelve packed parity tests before
looking up a crossing value or testing any cyclic order.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

private theorem offset0 : ∀ y : Fin 12,
    Screened true (triangles 0 ⟨0 + y.val, by omega⟩) := by
  intro y
  fin_cases y <;> unfold Screened RightTest <;> decide +kernel

private theorem offset12 : ∀ y : Fin 12,
    Screened true (triangles 0 ⟨12 + y.val, by omega⟩) := by
  intro y
  fin_cases y <;> unfold Screened RightTest <;> decide +kernel

private theorem offset24 : ∀ y : Fin 12,
    Screened true (triangles 0 ⟨24 + y.val, by omega⟩) := by
  intro y
  fin_cases y <;> unfold Screened RightTest <;> decide +kernel

private theorem base (y : Fin 36) : Screened true (triangles 0 y) := by
  by_cases a : y.val < 12
  · simpa only [zero_add] using offset0 ⟨y.val, a⟩
  by_cases b : y.val < 24
  · have eq : y = ⟨12 + (y.val - 12), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [eq]
    exact offset12 ⟨y.val - 12, by omega⟩
  have eq : y = ⟨24 + (y.val - 24), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [eq]
  exact offset24 ⟨y.val - 24, by omega⟩

private theorem positive : ∀ (x : Fin 11) (y : Fin 36), x.val + 1 ≤ y.val →
    Screened true (triangles ⟨x.val + 1, by omega⟩ y) := by
  intro x
  fin_cases x <;> unfold Screened RightTest <;> decide +kernel

theorem triangles_first (x : Fin 12) (y : Fin 36) (h : x.val ≤ y.val) :
    Screened true (triangles ⟨x.val, by omega⟩ y) := by
  by_cases z : x.val = 0
  · simp only [z]
    exact base y
  have eq : (⟨x.val, by omega⟩ : Fin 36) = ⟨x.val - 1 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [eq]
  exact positive ⟨x.val - 1, by omega⟩ y (by dsimp; omega)

end ConductorDescent.SmallNorm.Time.Ten
