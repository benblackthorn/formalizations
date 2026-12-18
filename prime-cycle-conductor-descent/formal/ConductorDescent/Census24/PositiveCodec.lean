module

public import ConductorDescent.Census24.PositiveTally

/-!
# Reading repeated blocks

The doubling rule builds a concatenation of identical blocks.
The same observation describes the mask used for each step
of index expansion.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

theorem pack_append (w x n k : ℕ) :
    pack w (fun _ => x) (n+k) =
      pack w (fun _ => x) n + 2^(w*n)*pack w (fun _ => x) k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [← Nat.add_assoc, pack, ih, pack, Nat.add_mul, Nat.mul_comm n w, pow_add]
    ring

theorem tile_eq (w x : ℕ) {k n : ℕ} (h : n ≤ 2^k) :
    tile w x k n = pack w (fun _ => x) n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 ∨ n = 1 := by simp only [pow_zero] at h; omega
    rcases this with rfl|rfl <;> simp [tile, pack]
  | succ k ih =>
    rw [pow_succ] at h
    have ht := ih (n := n/2) (by omega)
    simp only [tile, ht, Nat.shiftLeft_eq, Nat.mul_comm _ (2^_), ← pack_append]
    by_cases hn : n%2 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hn)]
      exact congrArg _ (by omega : n/2+n/2=n)
    rw [ite_eq_right (mt beq_iff_eq.mp hn)]
    have he : n = 1+(n/2+n/2) := by omega
    conv_rhs => rw [he, pack_append]
    simp [pack]

theorem test_pack {i w n : ℕ} {f : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ j < n, f j < 2^w) (hi : i < n*w) :
    (pack w f n).testBit i = (f (i/w)).testBit (i%w) := by
  have hh := piece_pack hw hf ((Nat.div_lt_iff_lt_mul hw).mpr hi)
  have h := congrArg (fun x : ℕ => x.testBit (i%w)) hh
  simpa only [piece, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i hw),
    Bool.true_and, Nat.testBit_shiftRight, Nat.mul_comm (i/w) w, Nat.div_add_mod] using h

theorem test_tile {i w x k n : ℕ} (hw : 0 < w) (hx : x < 2^w) (h : n ≤ 2^k)
    (hi : i < n*w) : (tile w x k n).testBit i = x.testBit (i%w) := by
  rw [tile_eq w x h]
  exact test_pack hw (fun _ _ => hx) hi

theorem units_eq (n : ℕ) : units n = pack 17 (fun _ => 1) n := by
  rw [units, Nat.shiftLeft_eq, one_mul]
  apply Nat.div_eq_of_eq_mul_left (by decide)
  have he : 2^(17*n) = pack 17 (fun _ => 1) n * 131071 + 1 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pack, Nat.mul_comm n 17, ih]
      ring
  omega

end ConductorDescent.Pentagon.Positive
