module

public import ConductorDescent.Applications.TwinChecks
public import ConductorDescent.Applications.TwinUpper

/-!
# Membership of the proposed placements

Read all three membership columns literally. The two
weight masks do not overlap, and their combined mass is
nine. The first mask is a canonical ten-set.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

/-- The proposed triple at address i. -/
@[expose]
def item (i : ℕ) : Triple :=
  (read ten i, read once i, read twiceSites i)

variable {i : ℕ}

theorem width (hi : i < 59803) : i < OddCatalog.width := hi.trans_le (by decide)

theorem normal_item (hi : i < 59803) : Normal (item i).1 := by
  have hb := width hi
  constructor
  · apply (bit_size hb (by decide : 10 < 30)).mp
    rw [admissible.1]
    exact mask_bit hi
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
      ¬((ten j.val &&& (once j.val ||| twiceSites j.val)) |||
        (once j.val &&& twiceSites j.val)).testBit i = true := by
    intro he
    have hh : collisions.testBit i = true := Plane.anyBit_iff.mpr ⟨_, j.val_lt, he⟩
    rw [admissible.2.2.1, Nat.zero_testBit] at hh
    contradiction
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hn
  simp only [item, Finset.disjoint_left, mem_read]
  exact ⟨fun j hx hy => hn j (.inl ⟨hx, .inl hy⟩),
    fun j hx hy => hn j (.inl ⟨hx, .inr hy⟩), fun j hx hy => hn j (.inr ⟨hx, hy⟩)⟩

theorem mass (hi : i < 59803) : (item i).2.1.card + 2 * (item i).2.2.card = 9 := by
  have he := mask_bit hi
  rw [← admissible.2.1] at he
  obtain ⟨d, hd, h⟩ := Plane.anyBit_iff.mp he
  rw [sizes, Nat.testBit_and, Bool.and_eq_true, bit_size (width hi) (by omega),
    bit_size (width hi) (by omega)] at h
  simp only [item]
  omega

theorem read_weights (i : ℕ) {j : ℕ} (hj : j < 29) :
    (weights j).atBit i = weight (item i).2.1 (item i).2.2 j := by
  have hn : (once (j % 29)).testBit i = true → (twiceSites (j % 29)).testBit i ≠ true := by
    simpa only [item, mem_read, ZMod.val_natCast] using
      (show (j : ZMod 29) ∈ (item i).2.1 → (j : ZMod 29) ∉ (item i).2.2 from
        fun hx => Finset.disjoint_left.mp (separate i).2.2 hx)
  simp only [weights, OddCatalog.small_eq, Lanes.atBit, Nat.testBit_or, Nat.zero_testBit,
    weight, item, ink, mem_read, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at *
  cases hs : (once j).testBit i <;> cases ht : (twiceSites j).testBit i <;>
    first | decide | exact (hn hs ht).elim

end ConductorDescent.Twin
