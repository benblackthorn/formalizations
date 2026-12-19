module

public import ConductorDescent.NineMotion.Middle.Reading

/-!
# Transposing eighteen consecutive blocks

Write an index as 3000 times a block number plus an offset.
Place the chosen bit from that field at eighteen times its
offset plus its block number. The same permutation serves
for every column.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Lanes Pentagon.Binary

/-- Move a position in 18 blocks of 3000 to its transposed index. -/
@[expose] def position (a : ℕ) := a%3000*18 + a/3000
/-- Original position of bit b after transposition. -/
@[expose] def source (b : ℕ) := b%18*3000 + b/18

theorem inverse {a : ℕ} (ha : a < 54000) : source (position a) = a := by
  unfold source position
  omega

/-- The bth block of 3000 consecutive 18-bit fields. The mask avoids dividing
the whole column by a 54,001-bit integer each time we read a block. -/
@[expose] def part (x b : ℕ) :=
  OddCatalog.small (fun t => (x >>> (t*54000)) &&& ((1 <<< 54000)-1)) b

private theorem part_eq (x b : ℕ) : part x b = piece x (b*54000) 54000 := by
  have mask (a n : ℕ) : (x >>> a) &&& ((1 <<< n)-1) = piece x a n := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, piece]
  rw [part, OddCatalog.small_eq]
  exact mask _ _

/-- Collect bit j of every field in the first b blocks in transposed order. -/
@[expose] def transpose (x j : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 =>
    transpose x j b ||| (((part x b >>> j) &&& stripe 3000 18) <<< b)

private theorem cell {r b c j : ℕ} (hr : r < 3000) (hb : b < 18) (hc : c < 18)
    (hj : j < 18) (x : ℕ) :
    ((((part x b >>> j) &&& stripe 3000 18) <<< b).testBit (r*18+c)) =
      (decide (b = c) && x.testBit ((3000*c+r)*18+j)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases he : b = c
  · subst b
    rw [decide_eq_true (show c ≤ r*18+c by omega),Nat.add_sub_cancel,Nat.testBit_and,one
      (by decide) hr,Bool.and_true,part_eq,piece,Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow,decide_eq_true (show j+r*18 < 54000 by omega),
      Nat.testBit_shiftRight,show c*54000+(j+r*18) = (3000*c+r)*18+j by omega]
    simp
  rw [decide_eq_false he,Bool.false_and]
  by_cases hl : b ≤ r*18+c
  · rw [Nat.testBit_and]
    have hh := alone (by decide : 0 < 18) (by omega : (r*18+c-b)/18 < 3000)
      (Nat.mod_lt (r*18+c-b) (by decide : 0 < 18))
    rw [Nat.mul_comm _ 18,Nat.div_add_mod,
      decide_eq_false (show ¬ (r*18+c-b)%18 = 0 by omega)] at hh
    rw [hh,Bool.and_false,Bool.and_false]
  rw [decide_eq_false hl,Bool.false_and]

private theorem partial_bit {n r c j : ℕ} (hn : n ≤ 18) (hr : r < 3000)
    (hc : c < 18) (hj : j < 18) (x : ℕ) :
    (transpose x j n).testBit (r*18+c) =
      (decide (c < n) && x.testBit ((3000*c+r)*18+j)) := by
  induction n with
  | zero => simp [transpose]
  | succ n ih =>
    rw [transpose,Nat.testBit_or,ih (by omega),cell hr hn hc hj,
      ← Bool.and_or_distrib_right]
    congr 1
    rw [Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    omega

theorem transpose_bit {a j : ℕ} (ha : a < 54000) (hj : j < 18) (x : ℕ) :
    (transpose x j 18).testBit (position a) = x.testBit (a*18+j) := by
  rw [position,partial_bit le_rfl (by omega) (by omega) hj,decide_eq_true (by omega :
    a/3000 < 18),Bool.true_and,show 3000*(a/3000)+a%3000 = a from Nat.div_add_mod a 3000]

end ConductorDescent.NineMotion.Middle.Rows
