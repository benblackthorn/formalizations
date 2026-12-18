module

public import ConductorDescent.Census24.OddSearchWord

/-!
# Listing the matching blocks

A row contributes at most one hundred blocks. Bisect the mask
of matching keys and skip empty intervals. Matching the two
rows once suffices for both pairs of opposite projected digits.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

/-- The two triples of one row at a pair of opposite digits. -/
@[expose]
def blocks (l : List ℕ) := (triples l) ×ˢ (triples l)

/-- Read the indicated blocks from an interval of length 2^n. -/
@[expose]
def select (bs : List Block) : ℕ → ℕ → ℕ → List Block
  | 0, lo, m => if m == 0 then [] else [bs.getD lo ([],[])]
  | n+1, lo, m =>
    if m == 0 then [] else
      let w := 2^n
      select bs n lo (m &&& (2^(64*w)-1)) ++ select bs n (lo+w) (m >>> (64*w))

/-- One block in each row. -/
abbrev Meeting := Block × Block

/-- Pairs of blocks passing the two matching conditions. -/
@[expose]
def meetings (q : ℕ) (x y : List ℕ) : List Meeting :=
  let bs := blocks y
  (blocks x).flatMap fun b => (select bs 7 0 (hits q b bs)).map (b,·)

variable {q : ℕ} {x y : List ℕ} {b c : Block}

private theorem short (h : y.length = 4) : (blocks y).length ≤ 2^7 := by
  have ht : (triples y).length ≤ 10 := by
    refine (List.dedup_sublist _).length_le.trans ?_
    rw [List.length_sublistsLen, List.length_cons, h]
    decide
  rw [blocks, List.length_product]
  exact (Nat.mul_le_mul ht ht).trans (by decide)

private theorem retained {bs : List Block} {n i lo m : ℕ}
    (hi : i < 2^n) (h : m.testBit (64*i) = true) :
    bs.getD (lo+i) ([],[]) ∈ select bs n lo m := by
  induction n generalizing i lo m with
  | zero =>
    have hn : m ≠ 0 := by intro he; simp [he] at h
    have he : i = 0 := by omega
    simp [select, hn, he]
  | succ n ih =>
    have hn : m ≠ 0 := by intro he; simp [he] at h
    rw [select, ite_eq_right (by simpa using hn : ¬(m == 0) = true), List.mem_append]
    rw [pow_succ] at hi
    by_cases ht : i < 2^n
    · apply Or.inl
      apply ih ht
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, h, Bool.true_and, decide_eq_true]
      omega
    right
    have he : lo+i = lo+2^n+(i-2^n) := by omega
    rw [he]
    apply ih (by omega)
    rw [Nat.testBit_shiftRight, show 64*2^n+64*(i-2^n) = 64*i by omega]
    exact h

theorem meet (ha : b ∈ blocks x) (hb : c ∈ blocks y) (hy : y.length = 4)
    (he : key q false b = key q true c) : (b,c) ∈ meetings q x y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
  have hh := retained (bs := blocks y) (lo := 0)
    (lt_of_lt_of_le hi (short hy)) (hits_true hi he)
  rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at hh
  exact List.mem_flatMap.mpr ⟨b,ha,List.mem_map.mpr ⟨_,hh,rfl⟩⟩

end Parity

end ConductorDescent.Census24.OddLabels
