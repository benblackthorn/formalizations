module

public import Cyc22SquareEncoding
public import Cyc22SquareTrimming
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Sign of the combined size of the two site masks. -/
@[expose] def signedUnit (p : Masks) : ℤ := (-1 : ℤ)^(p.1.card+p.2.card)

/-- The even-row pulse, not the maximum of four terms. -/
@[expose] def pulse (p : Masks) : ℕ :=
  (keys p.1 0).card + doubles p.2 - max p.1.card p.2.card

/-- Excess of the first majority size plus the second double count over the larger size. -/
@[expose] def inputExcess (p : Masks) : ℕ :=
  majority p.1 + doubles p.2 - max p.1.card p.2.card

/-- Sum of the two excesses with the roles of the masks exchanged. -/
@[expose] def bothExcess (p : Masks) : ℕ := inputExcess p + inputExcess p.swap

theorem unit_swap (p : Masks) : signedUnit p.swap = signedUnit p := by
  change (-1 : ℤ)^(p.2.card+p.1.card) = _
  rw [Nat.add_comm,signedUnit]

theorem unit_exchange (p : Masks) : signedUnit (exchangeRows p) = signedUnit p := by
  rw [signedUnit,exchangeRows_size]; rfl

theorem pulses (p : Masks) : inputExcess p = pulse p + pulse (exchangeRows p) := by
  have ht := key_total p.1
  have hm := majority_doubles p.2
  have hi : doubles p.2 ≤ majority p.2 := by
    have hh := Finset.card_le_card
      (show keys p.2 0 ∩ keys p.2 1 ⊆ keys p.2 0 from Finset.inter_subset_left)
    rw [key_inter] at hh
    rw [← key_majority]
    exact hh.trans (le_max_left _ _)
  unfold inputExcess pulse
  rw [← key_majority,exchangeRows_size]
  change _ = _ + ((keys (pack (keys p.1 1) (keys p.1 0)) 0).card +
    doubles p.2 - max p.1.card p.2.card)
  rw [pack_even]
  omega

private theorem reindex_involution (f : Masks → Masks) (hf : Function.Involutive f)
    (hu : ∀ p, signedUnit (f p) = signedUnit p) (g : Masks → ℕ) :
    (∑ p : Masks, signedUnit p * (g (f p) : ℤ)) =
      ∑ p : Masks, signedUnit p * (g p : ℤ) := by
  exact Fintype.sum_equiv (hf.toPerm f) _ _ fun p => by
    change signedUnit p * _ = signedUnit (f p) * (g (f p) : ℤ)
    rw [hu]

/-- The four oriented pulses have equal signed sums. A tie has
not been counted twice: the pointwise identity precedes reindexing. -/
theorem four_pulses :
    (∑ p : Masks, signedUnit p * (bothExcess p : ℤ)) =
      4 * ∑ p : Masks, signedUnit p * (pulse p : ℤ) := by
  have hT := reindex_involution Prod.swap (fun _ => rfl) unit_swap inputExcess
  have hR := reindex_involution exchangeRows exchangeRows_involutive unit_exchange pulse
  have hu : (∑ p : Masks, signedUnit p * (inputExcess p : ℤ)) =
      2 * ∑ p : Masks, signedUnit p * (pulse p : ℤ) := by
    simp only [pulses,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    rw [hR,two_mul]
  simp only [bothExcess,Nat.cast_add,mul_add,Finset.sum_add_distrib]
  rw [hT,hu]
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
