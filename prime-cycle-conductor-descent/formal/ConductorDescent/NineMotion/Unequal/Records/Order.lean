module

public import ConductorDescent.NineMotion.Unequal.Records.Valid

/-!
# Strict ordering and page separation

The last bit in the comparison key is determined by the three
membership fields. Hence strictly increasing keys force distinct
records. Separate bounds on the hole indices distinguish pages.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Triples Nineteen.SignedKeys Pentagon.Binary Finset
open Twin renaming Triple → Record

variable {i j n k l h : ℕ} {P : Bank}

private theorem ordered_tests (hv : Verified P n k l h) :
    ((gt (fill l) (field P 58) 29 ||| gt (field P 58) (fill h) 29) &&&
      (2 ^ n - 1)) = 0 ∧
    gt (fun j => key P n j >>> 1) (key P n) 88 = 2 ^ (n-1) - 1 := by
  simpa only [order, Bool.and_eq_true, beq_iff_eq] using hv.ordered

theorem Verified.bounds (hv : Verified P n k l h) (hi : i < n) :
    l ≤ index (record P i).1 ∧ index (record P i).1 ≤ h := by
  have hw := hi.trans_le hv.width_le
  have h₁ := ordered_tests hv
  have hb := congrArg (fun x : ℕ => x.testBit i) h₁.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true, Nat.zero_testBit, ← Bool.not_eq_true, Bool.or_eq_true, polarity hw,
    read_fill hw hv.bound, read_fill hw (hv.range.trans_lt hv.bound)] at hb
  simp only [value, index_read] at hb
  simp only [record]
  omega

private theorem step (hv : Verified P n k l h) (hi : i+1 < n) :
    value (key P n) 88 i < value (key P n) 88 (i+1) := by
  have hw : i < width := (Nat.lt_succ_self _).trans (hi.trans_le hv.width_le)
  have hs := complete_bit (show i < n-1 by omega) (ordered_tests hv).2
  rw [polarity hw] at hs
  simp only [value, Nat.testBit_shiftRight, Nat.add_comm 1 i] at hs
  exact hs

private theorem increasing (hv : Verified P n k l h) (hi : i < j) (hj : j < n) :
    value (key P n) 88 i < value (key P n) 88 j := by
  induction j, hi using Nat.le_induction with
  | base => exact step hv hj
  | succ j _ ih => exact (ih (by omega)).trans (step hv hj)

private theorem read_bit_eq {A : ℕ → ℕ} (h : read A i = read A j)
    {d : ℕ} (hd : d < 29) : (A d).testBit i = (A d).testBit j := by
  have he := congrArg (fun S : Part => (d : ZMod 29) ∈ S) h
  simpa only [mem_read, ZMod.val_natCast_of_lt hd, eq_iff_iff, ← Bool.eq_iff_iff] using he

private theorem key_eq (hv : Verified P n k l h) (hi : i < n) (hj : j < n)
    (he : record P i = record P j) :
    value (key P n) 88 i = value (key P n) 88 j := by
  apply Triples.rank_congr
  intro d _
  rw [key]
  split
  · exact read_bit_eq (A := field P 0) (congrArg (fun x : Record => x.2.2) he) (by assumption)
  split
  · exact read_bit_eq (A := field P 29) (congrArg (fun x : Record => x.2.1) he) (by omega)
  split
  · exact read_bit_eq (A := field P 58) (congrArg Prod.fst he) (by omega)
  rw [Bool.eq_iff_iff, outside_bit, outside_bit, and_iff_right hi, and_iff_right hj,
    keep_bit hi hv.width_le, keep_bit hj hv.width_le, he]

theorem Verified.distinct (hv : Verified P n k l h) :
    Set.InjOn (record P) ↑(Finset.range n) := by
  intro i hi j hj he
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  have hh := key_eq hv h₁ h₂ he
  rcases lt_trichotomy i j with hl | hl | hl
  · exact ((increasing hv hl h₂).ne hh).elim
  · exact hl
  exact ((increasing hv hl h₁).ne hh.symm).elim

end ConductorDescent.NineMotion.Unequal
