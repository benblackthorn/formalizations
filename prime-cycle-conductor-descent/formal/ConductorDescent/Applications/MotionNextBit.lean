module

public import ConductorDescent.Applications.MotionBits

/-!
# Reading a later bit as the second bit

Let m be 4, 8 or 16. Suppose height zero occurs and each
parity class is constant modulo m. Reading the bit at m in
place of the bit at two then respects the differences,
including negative odd differences.
-/

public section

namespace ConductorDescent.Motion

/-- The low bit and the quotient by m. The new high bit is read
by reducing this integer modulo four. -/
@[expose]
def later (m x : ℤ) : ℤ := 2 * (x / m) + x % 2

variable {m : ℤ} {U V : Heights}

theorem later_parity (m x : ℤ) : later m x % 2 = x % 2 := by
  unfold later
  omega

private theorem later_sub (hm : m = 4 ∨ m = 8 ∨ m = 16) (x y : ℤ)
    (h : x % m = 0 ∧ y % 2 = 1 ∨ y % m = 0 ∨ x % m = y % m) :
    later m (x - y) = later m x - later m y := by
  unfold later
  rcases hm with rfl | rfl | rfl <;> omega

theorem Unsplit.compatible (h : Unsplit m U) (hm : m = 4 ∨ m = 8 ∨ m = 16)
    (h₀ : ∃ i, U i = 0) : Compatible (later m) U := by
  obtain ⟨k, hk⟩ := h₀
  have he (i) (hi : U i % 2 = 0) : U i % m = 0 := by
    rw [h i k (by rw [hk, Int.zero_emod, hi]), hk, Int.zero_emod]
  intro i j
  apply later_sub hm
  by_cases hj : U j % 2 = 0
  · exact Or.inr (Or.inl (he j hj))
  by_cases hi : U i % 2 = 0
  · exact Or.inl ⟨he i hi, by omega⟩
  exact Or.inr (Or.inr (h i j (by omega)))

end ConductorDescent.Motion
