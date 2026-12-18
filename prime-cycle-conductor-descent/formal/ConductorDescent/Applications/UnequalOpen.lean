module

public import ConductorDescent.Applications.UnequalFrame
public import ConductorDescent.Applications.UnequalTen

/-!
# A canonical frame cannot have ten sites at two

The signed supports locate a unique record in the checked
list. The common sites choose one restoration in the
interval for those support sizes.
-/

public section

namespace ConductorDescent.Unequal

open Triples
open Progression (Coeffs)

variable {A X Z : Part} {u v : Coeffs}

theorem Frame.record (h : Frame A X Z u v) (ha : Reduced A) :
    ∃ i < 124000, item i = (A, X \ Z, Z \ X) :=
  lookup (mem_triples.mpr ⟨ha, h.anchor, h.difference⟩)

theorem Frame.not_closed (h : Frame A X Z u v) (ha : Reduced A) :
    ¬Closed (X \ Z).card (Z \ X).card := by
  intro hc
  obtain ⟨i, hi, he⟩ := h.record ha
  have hx := Finset.card_sdiff_add_card_inter X Z
  have hz := Finset.card_sdiff_add_card_inter Z X
  rw [Finset.inter_comm, h.right] at hz
  have hs := h.size
  have hb : (addresses (X \ Z).card (Z \ X).card).testBit i = true := by
    rw [addresses, Nat.testBit_and, Bool.and_eq_true, bit_size (width hi) (by omega),
      bit_size (width hi) (by omega)]
    exact ⟨congrArg (fun x : Twin.Triple => x.2.1.card) he,
      congrArg (fun x : Twin.Triple => x.2.2.card) he⟩
  rcases hc with hz' | ⟨a, w, d, hq, hw, ht⟩
  · rw [hz', Nat.zero_testBit] at hb
    contradiction
  rw [hq, Nat.testBit_shiftLeft, DigitCheck.mask, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
  have he' : item (a + (i - a)) = (A, X \ Z, Z \ X) := by rwa [Nat.add_sub_cancel' hb.1]
  refine no_window (u := u) (v := v) ht hb.2 hw he' h.capacity h.common (by omega) ?_
  rw [(split X Z).1, (split X Z).2,
    show 19 - (X \ Z).card + (Z \ X).card = 24 - X.card by omega]
  exact h.test

theorem Frame.not_ten (h : Frame A X Z u v) (ha : Reduced A) : X.card ≠ 10 := by
  intro hx
  have hl := Finset.card_sdiff_add_card_inter X Z
  have hr := Finset.card_sdiff_add_card_inter Z X
  rw [Finset.inter_comm, h.right] at hr
  apply h.not_closed ha
  rw [show (X \ Z).card = (Z \ X).card + 5 by omega]
  exact ten _ (by omega)

end ConductorDescent.Unequal
