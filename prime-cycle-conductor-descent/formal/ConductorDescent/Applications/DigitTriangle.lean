module

public import ConductorDescent.Applications.DigitScore

/-!
# Coordinates of a symmetric square

List products with the larger index first. The products with
larger index below k occupy exactly the first triangular number
of positions.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Number of products on the first k coordinates. -/
@[expose]
def triangle : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangle k + (k + 1)

/-- A word of products in triangular order. -/
@[expose]
def Products (d : ℕ) (z y : Word) : Prop :=
  ∀ i < d, ∀ j ≤ i, z (triangle i + j) = y i * y j

variable {i j k d : ℕ} {z y : Word}

theorem tri_mono : Monotone triangle := by
  apply monotone_nat_of_le_succ
  intro n
  rw [triangle]
  omega

theorem tri_lt (hi : i < k) (hj : j ≤ i) : triangle i + j < triangle k := by
  have hs := tri_mono hi
  rw [triangle] at hs
  omega

theorem product_index (h : k < triangle d) :
    ∃ i < d, ∃ j ≤ i, k = triangle i + j := by
  induction d with
  | zero => simp [triangle] at h
  | succ d ih =>
    by_cases he : k < triangle d
    · obtain ⟨i, hi, j, hj, rfl⟩ := ih he
      exact ⟨i, by omega, j, hj, rfl⟩
    rw [triangle] at h
    exact ⟨d, by omega, k - triangle d, by omega, by omega⟩

theorem has_products (d : ℕ) (y : Word) : ∃ z, Products d z y := by
  classical
  have h (r : ℕ) : ∃ x, ∀ i < d, ∀ j ≤ i, triangle i + j = r → x = y i * y j := by
    by_cases hr : r < triangle d
    · obtain ⟨a, _, b, hb, rfl⟩ := product_index hr
      refine ⟨y a * y b, fun i _ j hj he => ?_⟩
      rcases lt_trichotomy i a with h | rfl | h
      · have := tri_lt h hj
        omega
      · rw [Nat.add_left_cancel he]
      have := tri_lt h hb
      omega
    refine ⟨0, fun i hi j hj he => ?_⟩
    exact (hr (he ▸ tri_lt hi hj)).elim
  choose z hz using h
  exact ⟨z, fun i hi j hj => hz _ i hi j hj rfl⟩

theorem Products.scale (h : Products d z y) (a : ZMod 5) :
    Products d (fun i => a ^ 2 * z i) (fun i => a * y i) := by
  intro i hi j hj
  dsimp only
  rw [h i hi j hj, pow_two]
  ac_rfl

end ConductorDescent.DigitCheck
