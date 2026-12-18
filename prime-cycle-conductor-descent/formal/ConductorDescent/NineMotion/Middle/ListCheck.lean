module

public import ConductorDescent.NineMotion.Middle.Subsets
public import ConductorDescent.NineMotion.Middle.Maximum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Checking size and strict order

The low bits of the membership columns count sites in
parallel. Reading those columns one field higher gives the
comparison with the next mask.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Lanes Triples Finset Pentagon.Binary

/-- Sum the first n entries of f. -/
@[expose] def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_sum (f : ℕ → ℕ) (n : ℕ) : (tally f n : ℤ) = ∑ i ∈ range n, (f i : ℤ) := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,Nat.cast_add,ih,sum_range_succ]

/-- All masks have size five and are listed in strict order. -/
@[expose] def sorted (i : ℕ) : Prop :=
  tally (free i) 29 = 5 * stripe (length i) 18 ∧
  Scan.greater (fun j => free i j >>> 18) (free i) 29 = stripe (length i - 1) 18

variable {i j a b : ℕ}

theorem free_mask (i j : ℕ) : free i j &&& stripe (length i) 18 = free i j := by
  rw [free,OddCatalog.small_eq]
  split
  · exact Nat.zero_and _
  simp only [Nat.and_assoc,Nat.and_self]

private theorem bits (i : ℕ) (t : Site) :
    (free i t.val : ℤ) =
      word (length i) 18 (fun a => if t ∈ pick i a then 1 else 0) := by
  have h := select_flag (w := 18) (n := length i) (p := fun a => decide (t ∈ pick i a))
    (by decide) (free i t.val) (fun a _ => Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq,pick_mem]))
  rw [free_mask] at h
  rw [h]
  exact word_congr fun _ _ => by simp only [flag,decide_eq_true_eq]

private theorem counted (i : ℕ) :
    (tally (free i) 29 : ℤ) = word (length i) 18 (fun a => (pick i a).card) := by
  rw [tally_sum,OddCatalog.sum_sites]
  simp only [bits]
  have hh (a : ℕ) : ((pick i a).card : ℤ) =
      ∑ t, if t ∈ pick i a then (1:ℤ) else 0 := by simp
  simp only [word,hh,mul_sum]
  exact sum_comm

theorem sorted.size (h : sorted i) (ha : a < length i) : (pick i a).card = 5 := by
  have hv : fits (length i) 18 (fun a => (pick i a).card) := by
    intro b _
    dsimp only
    have : (pick i b).card ≤ 29 := by simpa [ZMod.card] using (pick i b).card_le_univ
    omega
  have he := counted i
  rw [h.1,Nat.cast_mul,stripe_word _ (by decide),times] at he
  have hv' : fits (length i) 18 (fun _ => (↑(5:ℕ) : ℤ) * 1) := fun _ _ => by dsimp only; decide
  have hh := Lanes.read hv (by decide) ha
  rw [← he,Lanes.read hv' (by decide) ha,Int.toNat_natCast] at hh
  exact hh.symm

private theorem next (h : sorted i) (ha : a+1 < length i) :
    index (pick i a) < index (pick i (a+1)) := by
  have he := one (by decide : 0 < 18) (by omega : a < length i - 1)
  rw [← h.2,Scan.greater_bit] at he
  simp only [Nat.testBit_shiftRight,Nat.add_comm 18 (a*18),index_read] at he
  simpa only [pick,Nat.succ_mul] using he

theorem sorted.strict (h : sorted i) (hab : a < b) (hb : b < length i) :
    index (pick i a) < index (pick i b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hx|rfl
    · exact (ih hx (by omega)).trans (next h hb)
    exact next h hb

end ConductorDescent.NineMotion.Middle.Rows
