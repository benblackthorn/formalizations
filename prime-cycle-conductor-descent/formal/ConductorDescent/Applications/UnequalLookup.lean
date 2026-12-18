module

public import ConductorDescent.Applications.UnequalEntries
import ConductorDescent.Applications.TwinGrouping

/-!
# The complete list of signed differences

The sorting bits depend only on the triple. Strict ordering
and the upper bound therefore prove coverage.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

variable {i j : ℕ}

theorem inverted_bit (hi : i < 124000) :
    inverted.testBit i = true ↔
      Triples.index (item i).2.2 < Triples.index (item i).2.1 ∧
        ∃ j < 6, (item i).2.1.card = j ∧ (item i).2.2.card = j := by
  rw [inverted, Nat.testBit_and, Bool.and_eq_true, OddCatalog.gt_bit (width hi),
    index_read, index_read, Plane.anyBit_iff]
  refine and_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  rw [Nat.testBit_and, Bool.and_eq_true, bit_size (width hi) (by omega),
    bit_size (width hi) (by omega)]
  rfl

private theorem same_tag (hi : i < 124000) (hj : j < 124000) (h : item i = item j)
    (k : ℕ) (hk : k < 111) : (tag k).testBit i = (tag k).testBit j := by
  have hs (c : ℕ → ℕ) (he : read c i = read c j) (l : ℕ) (hl : l < 29) :
      (c l).testBit i = (c l).testBit j := by
    have hh := Finset.ext_iff.mp he (l : ZMod 29)
    rw [mem_read, mem_read, ZMod.val_natCast_of_lt hl] at hh
    exact Bool.eq_iff_iff.mpr hh
  rw [item, item, Prod.mk.injEq, Prod.mk.injEq] at h
  rw [tag]
  split
  · by_cases h₁ : k < 29
    · exact hs up h.2.1 k h₁
    by_cases h₂ : k < 58
    · rw [← Nat.add_sub_cancel' (le_of_not_gt h₁)]
      exact hs down h.2.2 (k - 29) (by omega)
    rw [← Nat.add_sub_cancel' (le_of_not_gt h₂)]
    exact hs anchor h.1 (k - 58) (by omega)
  split
  · rw [Bool.eq_iff_iff, inverted_bit hi, inverted_bit hj, item, item, h.2.1, h.2.2]
  split
  · rw [fixed, Nat.testBit_xor, Nat.testBit_xor, mask_bit hi, mask_bit hj]
    refine congrArg (true ^^ ·) (Bool.eq_iff_iff.mpr ?_)
    rw [Plane.anyBit_iff, Plane.anyBit_iff]
    exact exists_congr fun l => and_congr_right fun hl => by
      rw [Nat.testBit_xor, Nat.testBit_xor, hs anchor h.1 _ hl,
        hs anchor h.1 _ (Nat.mod_lt _ (by decide))]
  split
  · rw [Nat.testBit_and, Nat.testBit_and, mask_bit hi, mask_bit hj, Bool.and_true,
      Bool.and_true, Bool.eq_iff_iff, bit_size (width hi) (by omega),
      bit_size (width hj) (by omega), h.2.2]
  rw [Nat.testBit_and, Nat.testBit_and, mask_bit hi, mask_bit hj, Bool.and_true,
    Bool.and_true, Bool.eq_iff_iff, bit_size (width hi) (by omega),
    bit_size (width hj) (by omega), h.2.1]

theorem lookup {x : Twin.Triple} (h : x ∈ triples) : ∃ i < 124000, item i = x := by
  have hi : Set.InjOn item (Finset.range 124000) := by
    intro i ha j hb hs
    have h₁ := Finset.mem_range.mp ha
    have h₂ := Finset.mem_range.mp hb
    exact Twin.ordered (label := tag) (n := 124000) (d := 111) (by decide)
      sorted h₁ h₂ (same_tag h₁ h₂ hs)
  have he : (Finset.range 124000).image item = triples := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact placed (Finset.mem_range.mp hi)
    rw [Finset.card_image_of_injOn hi, Finset.card_range]
    exact upper
  rw [← he, Finset.mem_image] at h
  exact h.imp fun _ hi => ⟨Finset.mem_range.mp hi.1, hi.2⟩

end ConductorDescent.Unequal
