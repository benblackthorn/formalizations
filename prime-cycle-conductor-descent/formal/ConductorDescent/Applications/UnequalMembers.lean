module

public import ConductorDescent.Applications.UnequalChecks
public import ConductorDescent.Applications.UnequalUpper

/-!
# Membership of the support sets

Read the proposed triples and their signs directly from
their three sets of columns.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

/-- One anchor and its positive and negative support masks. -/
@[expose]
def item (i : ℕ) : Twin.Triple := (read anchor i, read up i, read down i)

variable {i : ℕ}

theorem width (hi : i < 124000) : i < OddCatalog.width := hi.trans_le (by decide)

theorem card (hi : i < 124000) : (item i).1.card = 5 := by
  apply (bit_size (width hi) (by decide : 5 < 30)).mp
  rw [admissible.1]
  exact mask_bit hi

theorem reduced (hi : i < 124000) : Reduced (item i).1 := by
  have hb := width hi
  constructor
  · exact .inr (.inl (card hi))
  · apply bit_center hb
    have h := mask_bit hi
    rw [← admissible.2.2.2.1, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  apply bit_least hb
  rw [admissible.2.2.2.2, Nat.zero_testBit]

theorem separate (i : ℕ) :
    Disjoint (item i).1 (item i).2.1 ∧
    Disjoint (item i).1 (item i).2.2 ∧ Disjoint (item i).2.1 (item i).2.2 := by
  have hn (j : ZMod 29) :
      ¬((anchor j.val &&& (up j.val ||| down j.val)) |||
        (up j.val &&& down j.val)).testBit i = true := by
    intro he
    have hh : overlaps.testBit i = true := Plane.anyBit_iff.mpr ⟨_, j.val_lt, he⟩
    rw [admissible.2.2.1, Nat.zero_testBit] at hh
    contradiction
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hn
  simp only [item, Finset.disjoint_left, mem_read]
  exact ⟨fun j hx hy => hn j (.inl ⟨hx, .inl hy⟩),
    fun j hx hy => hn j (.inl ⟨hx, .inr hy⟩), fun j hx hy => hn j (.inr ⟨hx, hy⟩)⟩

theorem fits (hi : i < 124000) : Fits (item i).2.1.card (item i).2.2.card := by
  apply (sizes_bit (width hi)).mp
  rw [← allowed, admissible.2.1]
  exact mask_bit hi

theorem read_signs (i : ℕ) {j : ℕ} (hj : j < 29) :
    (signs j).atBit i = (ink (item i).2.1 - ink (item i).2.2) j := by
  have hn : (up (j % 29)).testBit i = true → (down (j % 29)).testBit i ≠ true := by
    simpa only [item, mem_read, ZMod.val_natCast] using
      (show (j : ZMod 29) ∈ (item i).2.1 → (j : ZMod 29) ∉ (item i).2.2 from
        fun hx => Finset.disjoint_left.mp (separate i).2.2 hx)
  simp only [signs, OddCatalog.small_eq, Lanes.atBit, Nat.testBit_or, Nat.zero_testBit,
    Pi.sub_apply, item, ink, mem_read, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at *
  cases hs : (up j).testBit i <;> cases ht : (down j).testBit i <;>
    first | decide | exact (hn hs ht).elim

end ConductorDescent.Unequal
