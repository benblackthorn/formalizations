module

public import PolynomialSums

/-! Unit weights and nonempty success events for the applications. -/

public section
open Classical
namespace PolynomialSums.Examples

/-- The constant weight one is admissible on any binary cube. -/
theorem unit_weight {n : ℕ} (x : V n) : ‖(1 : V n → ℂ) x‖ ≤ 1 :=
  (Complex.norm_of_nonneg zero_le_one).le

theorem exists_good_of_rare {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} {b : ℕ}
    (h : Rare P b) (hb : 1 ≤ b) : ∃ x, ¬ P x := by
  by_contra! hall
  have he : Nat.card {x // P x} = Fintype.card α := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card]
  unfold Rare at h
  rw [he] at h
  have h₂ : 1 < 2 ^ b := one_lt_pow₀ (by decide) (by omega)
  exact not_lt_of_ge h (by simpa using Nat.mul_lt_mul_of_pos_left h₂ (Fintype.card_pos (α := α)))

end PolynomialSums.Examples
