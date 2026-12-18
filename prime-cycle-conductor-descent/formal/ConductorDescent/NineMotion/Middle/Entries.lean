module

public import ConductorDescent.NineMotion.Middle.Disjoint
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Computing the first score for all possible partners

A conjunction of two membership columns records all
occurrences of a directed difference. The three types
of occurrences give the required score.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Lanes Triples Finset ThinProducts

/-- Two membership columns read at offset d. -/
@[expose] def overlaps (x y : ℕ → ℕ) (d : ℕ) : ℕ :=
  tally (fun j => x ((j+d)%29) &&& y j) 29

/-- All three types of ordered pair. -/
@[expose] def entries (i d : ℕ) : ℕ := OddCatalog.small (fun t =>
  overlaps (fixed i) (fixed i) t +
  overlaps (free i) (free i) t +
  overlaps (fixed i) (free i) t) d

private theorem count (A B : Mask) (d : Site) :
    (∑ t, if t+d ∈ A ∧ t ∈ B then (1:ℤ) else 0) = differenceCount A B d := by
  rw [column_count,← sum_boole]
  rw [← univ_inter A,← sum_ite_mem]
  simp only [mem_inter,mem_univ,true_and]
  apply Fintype.sum_equiv (Equiv.addRight d)
  intro x
  simp [ite_and]

variable {i : ℕ} {x y : ℕ → ℕ} {A B : ℕ → Mask}

private theorem occurrences
    (hx : ∀ a < length i, ∀ t : Site, (x t.val).testBit (a*18) = true ↔ t ∈ A a)
    (hy : ∀ a < length i, ∀ t : Site, (y t.val).testBit (a*18) = true ↔ t ∈ B a)
    (hz : ∀ j, y j &&& stripe (length i) 18 = y j) (d : ℕ) :
    (overlaps x y d : ℤ) =
      word (length i) 18 (fun a => differenceCount (A a) (B a) d) := by
  have he (t : Site) : (↑(x ((t.val+d)%29) &&& y t.val) : ℤ) =
      word (length i) 18 (fun a => if t+d ∈ A a ∧ t ∈ B a then 1 else 0) := by
    have hf := select_flag (w := 18) (n := length i)
      (p := fun a => decide (t+d ∈ A a ∧ t ∈ B a))
      (by decide) (x ((t.val+d)%29) &&& y t.val) (fun a ha => by
        rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,decide_eq_true_eq,hy a ha]
        have h := hx a ha (t+d)
        rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod] at h
        rw [h])
    rw [Nat.and_assoc,hz] at hf
    rw [hf]
    exact word_congr fun _ _ => by simp only [flag,decide_eq_true_eq]
  rw [overlaps,tally_sum,OddCatalog.sum_sites]
  simp only [he,word,← count,mul_sum]
  exact sum_comm

theorem entries_word (i t : ℕ) :
    (entries i t : ℤ) = word (length i) 18 (fun a => score (seed i) (pick i a) t) := by
  have hx (a : ℕ) (ha : a < length i) (x : Site) := @fixed_bit i a x ha
  have hy (a : ℕ) (_ : a < length i) (x : Site) := (@pick_mem i a x).symm
  have hz (j) : fixed i j &&& stripe (length i) 18 = fixed i j := by
    rw [fixed,OddCatalog.small_eq]
    split <;> simp
  rw [entries,OddCatalog.small_eq,Nat.cast_add,Nat.cast_add,occurrences hx hx hz,
    occurrences hy hy (free_mask i),occurrences hx hy (free_mask i),plus,plus]
  rfl

end ConductorDescent.NineMotion.Middle.Rows
