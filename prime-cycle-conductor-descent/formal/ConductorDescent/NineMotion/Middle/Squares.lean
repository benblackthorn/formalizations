module

public import ConductorDescent.NineMotion.Middle.Reduction
import Mathlib.Tactic.Ring

/-!
# Squaring the six-bit residues

Select copies of the same word according to the successive
bits of each residue. Their shifted sum computes the squares
without allowing a product to cross a field boundary.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes

/-- Move bit k of each 64-bit field to its low position. -/
@[expose] def marks (n x k : ℕ) := (x >>> k) &&& stripe n 64

/-- At step k, multiply each field by its value modulo 2^k. -/
@[expose] def squares (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => squares n x k + (mask 64 (marks n x k) x <<< k)

variable {n i j k : ℕ} {f : ℕ → ℤ}

theorem mark_word (hf : fits n 64 f) (hk : k < 64) :
    (marks n (word n 64 f).toNat k : ℤ) =
      word n 64 (flag fun i => (f i).toNat.testBit k) := by
  unfold marks
  apply select_flag (by decide)
  intro a ha
  rw [Nat.testBit_shiftRight,Nat.add_comm k,bit hf ha hk]

private theorem step (x : ℤ) (k : ℕ) :
    x * ↑(x.toNat % 2^k) + 2^k * (if x.toNat.testBit k then x else 0) =
      x * ↑(x.toNat % 2^(k+1)) := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  have hh : x.toNat / 2^k % 2 = 0 ∨ x.toNat / 2^k % 2 = 1 := by omega
  rcases hh with ht|ht <;> simp [ht]
  ring

private theorem partial_square (hf : fits n 64 f) (hk : k ≤ 6) :
    (squares n (word n 64 f).toNat k : ℤ) =
      word n 64 (fun i => f i * ↑((f i).toNat % 2^k)) := by
  induction k with
  | zero => simp [squares,word,Nat.mod_one]
  | succ k ih =>
    rw [squares,Nat.cast_add,ih (by omega),Nat.shiftLeft_eq,mul_comm,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,select (by decide) _ (mark_word hf (by omega)) hf,times,plus]
    exact word_congr fun _ _ => step _ _

theorem six_bits (hf : ∀ i < n, 0 ≤ f i ∧ f i < 64) : fits n 64 f :=
  fun a ha => by have := hf a ha; omega

theorem square_word (hf : ∀ i < n, 0 ≤ f i ∧ f i < 64) :
    (squares n (word n 64 f).toNat 6 : ℤ) = word n 64 (fun i => f i ^ 2) := by
  rw [partial_square (six_bits hf) le_rfl]
  refine word_congr fun a ha => ?_
  have hh := hf a ha
  rw [Nat.mod_eq_of_lt (by omega : (f a).toNat < 2^6),Int.toNat_of_nonneg hh.1,sq]

end ConductorDescent.NineMotion.Middle.Square
