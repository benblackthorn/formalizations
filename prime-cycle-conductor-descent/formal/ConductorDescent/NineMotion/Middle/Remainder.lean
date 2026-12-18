module

public import ConductorDescent.NineMotion.Middle.Weighted
public import ConductorDescent.NineMotion.Middle.Caps

/-!
# Reading the remaining row

Remove the first score, leaving the second score plus
fifteen at each site. The leading field records the size
of the smaller mask in the second row.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Triples Finset Pairs Lanes Pentagon.Binary

/-- Pack the first row’s contribution at all 29 lags in six-bit fields. -/
@[expose] def used (i a : ℕ) :=
  tally (fun t => 2^(t*6) * piece (entries i t) (a*18) 18) 29

/-- Subtract the first row from the time portion of target z. -/
@[expose] def remainder (i z a : ℕ) := high z - used i a

/-- Add the coding offset of fifteen to the second row’s score at lag t. -/
@[expose] def shifted (U V : Mask) (t : ℕ) := score U V t + 15

/-- Store the size of U above the 29 shifted scores for U and V. -/
@[expose] def code (U V : Mask) := (word 29 6 (shifted U V)).toNat + 2^174 * U.card

theorem valid_shifted {U V : Mask} (h : allowed U.card V.card) :
    fits 29 6 (shifted U V) := by
  intro t _
  have := score_range U V t
  unfold allowed at h
  unfold shifted
  omega

variable {i r a : ℕ} {d : Site} {U V : Mask}

private theorem entries_fit (h : sorted i) (hi : i < 183) (t : ℕ) :
    fits (length i) 18 (fun b => score (seed i) (pick i b) t) := by
  intro b hb
  have := score_range (seed i) (pick i b) t
  have := h.size hb
  have := Pairs.small hi
  dsimp only
  omega

theorem used_word (h : sorted i) (hi : i < 183) (ha : a < length i) :
    (used i a : ℤ) = word 29 6 (fun t => score (seed i) (pick i a) t) := by
  rw [used,tally_sum,word]
  apply sum_congr rfl
  intro t _
  have ht := Lanes.read (entries_fit h hi t) (by decide) ha
  rw [← entries_word,Int.toNat_natCast] at ht
  rw [ht,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.toNat_of_nonneg (score_range _ _ _).1]

theorem remove_first (h : sorted i) (ha : a < length i) (hm : Match i r d (pick i a) U V) :
    remainder i (target r d.val U.card) a = code U V := by
  have he : (word 29 6 (signal r d)).toNat =
      used i a + (word 29 6 (shifted U V)).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (natural hm.time_fit),Nat.cast_add,used_word h hm.seed_lt ha,
      Int.toNat_of_nonneg (natural (valid_shifted hm.other)),plus]
    refine word_congr fun t _ => ?_
    rw [signal,hm.time,shifted,add_assoc]
  rw [remainder,hm.read_high,he,code]
  omega

end ConductorDescent.NineMotion.Middle.Rows
