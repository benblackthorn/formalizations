module

public import ConductorDescent.Applications.SparseIntervals
public import ConductorDescent.Applications.UnequalObstruction

/-!
# A reflection at fifteen sites

The checked ranges contain every nonsymmetric signed support
when the left mask has fifteen sites. A remaining frame must
therefore have its anchor fixed by reflection.
-/

public section

namespace ConductorDescent.SparseRows

open Triples
open Progression (Coeffs)
open Unequal (Remaining)

variable {i : ℕ} {A X Z : Part} {u v : Coeffs}

theorem reflection (h : Remaining i A X Z u v) (hsize : X.card = 15) :
    Unequal.fixed.testBit i = true := by
  by_contra hn
  have hi := h.address
  have hr := h.record
  have hx := Finset.card_sdiff_add_card_inter X Z
  have hz := Finset.card_sdiff_add_card_inter Z X
  rw [Finset.inter_comm, h.data.right] at hz
  have hk : (X ∩ Z).card ≤ 5 := by omega
  obtain ⟨a, w, he, hw⟩ := complete _ hk
  have hb : (outside (X ∩ Z).card).testBit i = true := by
    have hs := congrArg (fun x : Twin.Triple => x.2.1.card) hr
    have ht := congrArg (fun x : Twin.Triple => x.2.2.card) hr
    dsimp only at hs ht
    rw [outside, Unequal.addresses, Nat.testBit_and, Nat.testBit_xor, DigitCheck.mask_bit hi,
      Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit_size (Unequal.width hi) (by omega),
      bit_size (Unequal.width hi) (by omega)]
    exact ⟨⟨hs.trans (by omega), ht.trans (by omega)⟩, by simp [hn]⟩
  rw [he, Nat.testBit_shiftLeft, DigitCheck.mask, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
  obtain ⟨b, d, p, hi', hp, hc⟩ := hw i hb.1 (by omega)
  rw [hi'] at hr
  refine hc.excludes (u := u) (v := v) (r := 24 - X.card) hp hr
    (h.data.capacity.trans (by omega)) h.data.common rfl ?_
  rw [(Unequal.split X Z).1, (Unequal.split X Z).2]
  exact h.data.test

end ConductorDescent.SparseRows
