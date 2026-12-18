module

public import ConductorDescent.Applications.TwinRanks
public import ConductorDescent.Applications.TripleSkew

/-!
# The coefficient at a ten-set address

An entry belongs to one translated position of a
membership column. The two lag columns have opposite signs.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

/-- Three masks on the cyclic group of order twenty-nine. -/
abbrev Triple := Part × Part × Part

/-- A proposed ten-set. -/
@[expose]
def seed (i : ℕ) := read start i

/-- The physical coefficient of either a support row or a skew row. -/
@[expose]
def entry (L : Part) (l i : ℕ) : ZMod 5 :=
  if l < 29 then if i = l then ink L i else 0
  else
    let t : ZMod 29 := ↑(l - 29 + 1 : ℕ)
    ink L (i + t) - ink L (i - t)

/-- Free count at an address, independent of a chosen window. -/
@[expose]
def rankDefect (i : ℕ) : ℕ := free 1 0 (pivot 1 29 43 (matrix i 1)) 29

variable {a b w v p q i l : ℕ}

theorem bundle_bit (a : ℕ) (hp : p < w) (i : ℕ) :
    (bundle a w i).testBit p = (start i).testBit (a + p) := by
  rw [bundle, OddCatalog.small_eq, Nat.testBit_and, Nat.testBit_shiftRight,
    mask_bit hp, Bool.and_true]

private theorem ink_at (a : ℕ) (hp : p < w) (i : ℕ) :
    (mark (bundle a w (i % 29))).atBit p = ink (seed (a + p)) i := by
  rw [at_mark, bundle_bit a hp, ink, seed]
  simp only [mem_read, ZMod.val_natCast]

private theorem shifted (hp : p < w) :
    (bundle a w l <<< (w * l)).testBit (i * w + p) =
      if i = l then (bundle a w l).testBit p else false := by
  rw [Nat.testBit_shiftLeft, Nat.mul_comm w l]
  rcases lt_trichotomy i l with h | rfl | h
  · have hh := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at hh
    simp [h.ne, show ¬l * w ≤ i * w + p by omega]
  · simp
  have hh := Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at hh
  simp [h.ne', bundle, OddCatalog.small_eq, DigitCheck.mask,
    show ¬i * w + p - l * w < w by omega]

theorem card_entry (hp : p < w) (hl : l < 43) (hi : i < 29) :
    coeff w p i (matrix a w l) = entry (seed (a + p)) l i := by
  rw [matrix, entry]
  split
  · rw [coeff, at_mark, shifted hp]
    split
    · rename_i he
      subst l
      rw [← at_mark]
      simpa only [Nat.mod_eq_of_lt hi] using ink_at a hp i
    rfl
  let t := l - 29 + 1
  rw [coeff_collect hp hi, at_diff, ink_at a hp, ink_at a hp]
  have ht : t ≤ 29 + i := by unfold t; omega
  change ink _ (↑(i + t : ℕ)) - ink _ (↑(29 + i - t : ℕ)) = _
  rw [Nat.cast_sub ht, Nat.cast_add i t, Nat.cast_add 29 i,
    ZMod.natCast_self, zero_add]

theorem same_rank (hp : p < w) (hq : q < v) (he : seed (a + p) = seed (b + q)) :
    free w p (pivot w 29 43 (matrix a w)) 29 = free v q (pivot v 29 43 (matrix b v)) 29 := by
  refine Agree.count ?_ hp hq
  intro l hl i hi
  rw [card_entry hp hl hi, card_entry hq hl hi, he]

end ConductorDescent.Twin
