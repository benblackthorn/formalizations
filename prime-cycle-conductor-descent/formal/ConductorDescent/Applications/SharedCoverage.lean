module

public import ConductorDescent.Applications.SharedComplete
import ConductorDescent.Applications.FoldedOrientation
import ConductorDescent.Applications.UnequalOpen

/-!
# Excluding each ordered five-site frame

Put the two signed supports in increasing order. At a fixed
support use the smaller lower count after reflection. Otherwise
every common subset is included directly.
-/

public section

namespace ConductorDescent.SharedSigns

open Triples

open Unequal (Frame Test item)
open Progression (Coeffs)

variable {i j k r : ℕ} {A P Q X Z G : Part} {u v : Coeffs}

private theorem at_position (hk : k ≤ 5) (hj : j = 6 ∨ 2 * j ≤ k)
    (hb : (positions j k).testBit i = true) (he : item i = (A, P, Q))
    (hn : (A ∪ P ∪ Q)ᶜ.card = 14 + 2 * k)
    (hs : G ⊆ (A ∪ P ∪ Q)ᶜ) (hg : G.card = k)
    (hl : j = 6 ∨ Unequal.fixed.testBit i = true ∧ (Folded.lower G).card = j)
    (ht : Test A (P ∪ G) (Q ∪ G) u v r) : False := by
  rcases complete j k hk hj with hh | ⟨a, w, hh, hw⟩
  · rw [hh, Nat.zero_testBit] at hb
    contradiction
  rw [hh, Nat.testBit_shiftLeft, DigitCheck.mask, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
  obtain ⟨b, d, p, hi, hp, hc⟩ := hw i hb.1 (by omega)
  rw [hi] at he hl
  exact hc.excludes hp he hn hs hg hl ht

theorem no_ordered (h : Frame A X Z u v) (hx : X.card = 5) (ha : Reduced A)
    (hle : Triples.index (X \ Z) ≤ Triples.index (Z \ X)) : False := by
  obtain ⟨i, hi, hr⟩ := h.record ha
  have hl := Finset.card_sdiff_add_card_inter X Z
  have hz := Finset.card_sdiff_add_card_inter Z X
  rw [Finset.inter_comm, h.right] at hz
  have hk : (X ∩ Z).card ≤ 5 := by omega
  have hn : (A ∪ X \ Z ∪ Z \ X)ᶜ.card = 14 + 2 * (X ∩ Z).card :=
    h.capacity.trans (by omega)
  have inv : Unequal.inverted.testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro hu
    have hd := ((Unequal.inverted_bit hi).mp hu).1
    rw [hr] at hd
    exact hle.not_gt hd
  have hc : (chosen (X ∩ Z).card).testBit i = true := by
    have hp := congrArg (fun x : Twin.Triple => x.2.1.card) hr
    have hq := congrArg (fun x : Twin.Triple => x.2.2.card) hr
    dsimp only at hp hq
    rw [chosen, Unequal.addresses, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_xor, DigitCheck.mask_bit hi, inv, Bool.true_xor, Bool.not_false,
      Bool.and_true, Bool.and_eq_true, bit_size (Unequal.width hi) (by omega),
      bit_size (Unequal.width hi) (by omega)]
    exact ⟨hp.trans (by omega), hq.trans (by omega)⟩
  by_cases hf : Unequal.fixed.testBit i = true
  · obtain ⟨G, u', v', hs, hg, hle', ht⟩ := Folded.oriented h hr hf
    have ht' := Folded.length G
    have hj : 2 * (Folded.lower G).card ≤ (X ∩ Z).card := by omega
    refine at_position hk (.inr hj) ?_ hr hn hs hg (.inr ⟨hf, rfl⟩) ht
    rw [positions, ite_eq_right (by omega), Nat.testBit_and, hc, hf, Bool.true_and]
  refine at_position (u := u) (v := v) (r := 24 - X.card)
    hk (.inl rfl) ?_ hr hn h.common rfl (.inl rfl) ?_
  · simp [positions, Nat.testBit_and, Nat.testBit_xor, DigitCheck.mask_bit hi, hc, hf]
  rw [(Unequal.split X Z).1, (Unequal.split X Z).2]
  exact h.test

end ConductorDescent.SharedSigns
