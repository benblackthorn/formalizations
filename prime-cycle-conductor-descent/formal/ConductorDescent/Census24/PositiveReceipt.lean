module

public import ConductorDescent.Census24.PositiveExpand
import ConductorDescent.Census24.PositivePositions

/-!
# Verification of the compact quarter table

The two residues recover each mask pair. Thus the tally bounds
the number of actual mask pairs accepted by a receipt.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

variable {x dense n a b : ℕ}

theorem listed (h : receipt x dense n = true) (ha : a < 462)
    (hu : admissible x a b = true) : dense.testBit (address a b) = true := by
  rwa [receipt_bit h ha]

private theorem partial_bound (x m : ℕ) (hm : m ≤ 462) :
    ((range m ×ˢ range m).filter fun p => admissible x p.1 p.2 = true).card ≤
      cost x := by
  rw [cost_eq]
  apply card_le_card_of_injOn (fun p => address p.1 p.2)
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
    exact ⟨address_lt (hp.1.1.trans_le hm),hp.2⟩
  intro p hp q hq he
  simp only [mem_coe, mem_filter, mem_product, mem_range] at hp hq
  have hp : p.1 < 462 ∧ p.2 < 462 := ⟨hp.1.1.trans_le hm,hp.1.2.trans_le hm⟩
  have hq : q.1 < 462 ∧ q.2 < 462 := ⟨hq.1.1.trans_le hm,hq.1.2.trans_le hm⟩
  change address p.1 p.2 = address q.1 q.2 at he
  apply Prod.ext
  · exact (address_left _ _ hp.1).symm.trans
      ((congrArg (·%462) he).trans (address_left _ _ hq.1))
  exact (address_right _ _ (Nat.lt_succ_of_lt hp.2)).symm.trans
    ((congrArg (·%463) he).trans (address_right _ _ (Nat.lt_succ_of_lt hq.2)))

private theorem partial_bounded (h : receipt x dense n = true) (m : ℕ) (hm : m ≤ 462) :
    ((range m ×ˢ range m).filter fun p =>
      dense.testBit (address p.1 p.2) = true).card ≤ n := by
  have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  refine le_trans (card_le_card ?_) ((partial_bound x m hm).trans he)
  intro p hp
  simp only [mem_filter, mem_product, mem_range] at hp ⊢
  rw [receipt_bit h (hp.1.1.trans_le hm)] at hp
  exact hp

theorem bounded (h : receipt x dense n = true) :
    ((range 462 ×ˢ range 462).filter fun p =>
      dense.testBit (address p.1 p.2) = true).card ≤ n :=
  partial_bounded h 462 le_rfl

end ConductorDescent.Pentagon.Positive
