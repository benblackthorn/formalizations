module

public import ConductorDescent.SmallNorm.BlockChoices

/-!
# Free blocks of total length at most eight

Once the marks are covered, the size alone determines the
lengths of the remaining blocks.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Blocks

variable {X : Multiset ℕ}

theorem three (h : Blocks X) (len : X.card = 3) :
    ∃ u : Fin (35 + 1), X = block 3 u := by
  cases h with
  | nil => simp at len
  | @tri u Y _ =>
    rw [Multiset.card_add, block_card] at len
    exact ⟨u, by rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero]⟩
  | pent _ _ | sept _ _ => rw [Multiset.card_add, block_card] at len; omega

theorem five (h : Blocks X) (len : X.card = 5) :
    ∃ u : Fin (21 + 1), X = block 5 u := by
  cases h with
  | nil => simp at len
  | @pent u Y _ =>
    rw [Multiset.card_add, block_card] at len
    exact ⟨u, by rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero]⟩
  | tri _ rest | sept _ rest =>
    rw [Multiset.card_add, block_card] at len
    have := rest.size
    omega

theorem six (h : Blocks X) (len : X.card = 6) :
    ∃ u v : Fin (35 + 1), X = block 3 u + block 3 v := by
  cases h with
  | nil => simp at len
  | tri u rest =>
    rw [Multiset.card_add, block_card] at len
    obtain ⟨v, rfl⟩ := rest.three (by omega)
    exact ⟨u, v, rfl⟩
  | pent _ rest | sept _ rest =>
    rw [Multiset.card_add, block_card] at len
    have := rest.size
    omega

theorem seven (h : Blocks X) (len : X.card = 7) :
    ∃ u : Fin (15 + 1), X = block 7 u := by
  cases h with
  | nil => simp at len
  | @sept u Y _ =>
    rw [Multiset.card_add, block_card] at len
    exact ⟨u, by rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero]⟩
  | tri _ rest | pent _ rest =>
    rw [Multiset.card_add, block_card] at len
    have := rest.size
    omega

theorem eight (h : Blocks X) (len : X.card = 8) :
    ∃ u : Fin (35 + 1), ∃ v : Fin (21 + 1), X = block 3 u + block 5 v := by
  cases h with
  | nil => simp at len
  | tri u rest =>
    rw [Multiset.card_add, block_card] at len
    obtain ⟨v, rfl⟩ := rest.five (by omega)
    exact ⟨u, v, rfl⟩
  | pent v rest =>
    rw [Multiset.card_add, block_card] at len
    obtain ⟨u, rfl⟩ := rest.three (by omega)
    exact ⟨u, v, add_comm _ _⟩
  | sept _ rest =>
    rw [Multiset.card_add, block_card] at len
    have := rest.size
    omega

end ConductorDescent.SmallNorm.Time.Blocks
