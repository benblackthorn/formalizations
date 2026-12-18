module

public import ConductorDescent.Applications.FoldedComplete
public import ConductorDescent.Applications.SparseCoverage
import ConductorDescent.Applications.FoldedOrientation

/-!
# The exclusion of fifteen sites

A surviving fifteen-site mask would force a fixed signed
support and a common part in one of the six oriented ranges.
The tested row combination there is incompatible with signs.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

open Progression (Coeffs)
open Unequal (Remaining)

variable {i : ℕ} {A X Z : Part} {u v : Coeffs}

theorem not_fifteen (h : Remaining i A X Z u v) (hsize : X.card = 15)
    (hf : Unequal.fixed.testBit i = true) : False := by
  have hi := h.address
  have hr := h.record
  have hx := Finset.card_sdiff_add_card_inter X Z
  have hz := Finset.card_sdiff_add_card_inter Z X
  rw [Finset.inter_comm, h.data.right] at hz
  have hk : (X ∩ Z).card ≤ 5 := by omega
  obtain ⟨G, u', v', hs, hg, hl, ht⟩ := oriented h.data hr hf
  have hlen := length G
  have hb : (inside (X ∩ Z).card).testBit i = true := by
    have hp := congrArg (fun x : Twin.Triple => x.2.1.card) hr
    have hq := congrArg (fun x : Twin.Triple => x.2.2.card) hr
    dsimp only at hp hq
    rw [inside, Unequal.addresses, Nat.testBit_and, Nat.testBit_and,
      Bool.and_eq_true, Bool.and_eq_true,
      bit_size (Unequal.width hi) (by omega), bit_size (Unequal.width hi) (by omega)]
    exact ⟨⟨hp.trans (by omega), hq.trans (by omega)⟩, hf⟩
  rcases complete (lower G).card _ hk (by omega) with he | ⟨a, w, he, hw⟩
  · rw [he, Nat.zero_testBit] at hb
    contradiction
  rw [he, Nat.testBit_shiftLeft, DigitCheck.mask, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
  obtain ⟨b, d, p, hi', hp, hc⟩ := hw i hb.1 (by omega)
  rw [hi'] at hr hf
  exact hc.excludes hp hr hf (h.data.capacity.trans (by omega)) hs hg rfl ht

end ConductorDescent.Folded
