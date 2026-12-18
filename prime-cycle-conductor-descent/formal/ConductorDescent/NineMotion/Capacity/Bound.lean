module

import ConductorDescent.NineMotion.Capacity.Read
public import ConductorDescent.NineMotion.Capacity.Checked

/-!
# What an eligible mask can cover

An ordinary step allows at most two incidences at its chosen
lag. In an exceptional step the sum of the four charges is at
most nine.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open Pentagon.Binary

variable {i k : ℕ} {xs s : List ℕ}

private theorem heavy_bit (hl : 3 ≤ tally i xs) (hh : tally i xs < 8) :
    (heavy xs).testBit i = true := by
  let a := compress xs
  let b := compress a.2
  let c := compress b.2
  have ha : digit (a.1.testBit i) + 2 * tally i a.2 = tally i xs :=
    tally_compress i xs
  have hb : digit (b.1.testBit i) + 2 * tally i b.2 = tally i a.2 :=
    tally_compress i a.2
  have hc : digit (c.1.testBit i) + 2 * tally i c.2 = tally i b.2 :=
    tally_compress i b.2
  change (c.1 ||| (a.1 &&& b.1)).testBit i = true
  rw [Nat.testBit_or, Nat.testBit_and]
  cases h₁ : a.1.testBit i <;> cases h₂ : b.1.testBit i <;> cases h₃ : c.1.testBit i <;>
    simp [digit, h₁, h₂, h₃] at ha hb hc ⊢ <;> omega

private theorem tally_copy (hi : i < 43) (hk : k < 4) (xs : List ℕ) :
    tally i (copy k xs) = tally (i+k*43) xs := by
  unfold copy
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, tally, tally, ih, Nat.testBit_shiftRight, Nat.add_comm (k*43),
      Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]

theorem single (hi : i < 28981) (hg : 172 ≤ i) (hn : ¬ pass.testBit i = true)
    (he : (eligible s).testBit i = true) (hs : s.length ≤ 5)
    (hv : ¬ (violation s).testBit i = true) :
    jump.testBit i = true ∧ tally i (charges s) ≤ 2 := by
  rw [violation, Nat.testBit_and, he, Bool.true_and, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    interval_bit (by decide), other_bit hi, Nat.testBit_or, Bool.or_eq_true,
    other_bit hi] at hv
  have ht := not_or.mp (fun h => hv (.inl ⟨⟨⟨hg, hi⟩, hn⟩, h⟩))
  refine ⟨by_contradiction ht.1, ?_⟩
  have hb := tally_bound i (charges s)
  rw [charges, List.length_map] at hb
  by_contra! h
  apply ht.2
  apply heavy_bit h
  unfold charges
  omega

theorem collective (hi : i < 43) (he : (eligible s).testBit i = true)
    (hs : s.length ≤ 5) (hv : ¬ (violation s).testBit i = true) :
    tally i (charges s) + tally (i+43) (charges s) + tally (i+86) (charges s) +
      tally (i+129) (charges s) ≤ 9 := by
  rw [violation, Nat.testBit_and, he, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hv
  by_contra! h
  apply hv
  right
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
  apply enough_bit
  · unfold four
    rw [tally_append, tally_append, tally_append, tally_copy hi (by decide),
      tally_copy hi (by decide), tally_copy hi (by decide), tally_copy hi (by decide)]
    exact h
  have hb := tally_bound i (four (charges s))
  simp only [four, copy, charges, List.length_append, List.length_map] at hb
  unfold four copy charges
  omega

end ConductorDescent.NineMotion.Capacity
