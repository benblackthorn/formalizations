module

public import ConductorDescent.Census24.OddKey

/-!
# Comparing one key with a list

Give each key sixty-four bits. A repeated query is compared
with the whole list by exclusive or. Six stages of shifts and
inclusive ors move any disagreement to the low bit of the
corresponding field.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

/-- A list of values with sixty-four bits per block. -/
@[expose]
def word (f : Block → ℕ) : List Block → ℕ
  | [] => 0
  | b::bs => Nat.add (f b) (Nat.shiftLeft (word f bs) 64)

/-- The low bit of each occupied field. -/
@[expose]
def units (bs : List Block) := word (fun _ => 1) bs

/-- Spread disagreements over a window of length 2^n. -/
@[expose]
def spread (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := spread x n
    Nat.lor y (Nat.shiftRight y (2^n))

/-- Retain the low bit in every matching field. -/
@[expose]
def hits (q : ℕ) (b : Block) (bs : List Block) :=
  let e := units bs
  let diff := Nat.xor (word (key q true) bs) (Nat.mul (key q false b) e)
  Nat.xor e (Nat.land e (spread diff 6))

private theorem repeated (x : ℕ) (bs : List Block) :
    x * units bs = word (fun _ => x) bs := by
  induction bs with
  | nil => exact mul_zero _
  | cons b bs ih =>
    change x*(1+(units bs <<< 64)) = x+(word _ bs <<< 64)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_add, mul_one, ← mul_assoc, ih]

private theorem small (q : ℕ) (s : Bool) (b : Block) : key q s b < 2^64 := by
  unfold key
  dsimp only
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact lt_trans (Nat.mod_lt _ (by decide)) (by decide : (2:ℕ)^44 < 2^64)

private theorem word_bit {f : Block → ℕ} (hf : ∀ b, f b < 2^64)
    {bs : List Block} {i : ℕ} (hi : i < bs.length) {j : ℕ} (hj : j < 64) :
    (word f bs).testBit (64*i+j) = (f bs[i]).testBit j := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    change (f b + (word f bs <<< 64)).testBit _ = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    cases i with
    | zero =>
      have he := Nat.testBit_mod_two_pow (f b + 2^64 * word f bs) 64 j
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf b), decide_eq_true hj,
        Bool.true_and] at he
      rw [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact he.symm
    | succ i =>
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.testBit_add, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (hf b), Nat.zero_add]
      exact ih (by simpa using hi)

private theorem clear {x i n : ℕ} (h : ∀ j < 2^n, x.testBit (i+j) = false) :
    (spread x n).testBit i = false := by
  induction n generalizing i with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    change (spread x n ||| (spread x n >>> 2^n)).testBit i = false
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff]
    rw [pow_succ] at h
    refine ⟨ih (fun j hj => h j (by omega)), ih (fun j hj => ?_)⟩
    rw [Nat.add_comm (2^n), Nat.add_assoc]
    exact h _ (by omega)

theorem hits_true {q : ℕ} {b : Block} {bs : List Block} {i : ℕ} (hi : i < bs.length)
    (h : key q false b = key q true bs[i]) :
    (hits q b bs).testBit (64*i) = true := by
  have hm : (units bs).testBit (64*i) = true := by
    exact (word_bit (f := fun _ => 1) (by intro; decide) hi (j := 0) (by decide)).trans
      (by decide)
  change (units bs ^^^ (units bs &&&
    spread (word (key q true) bs ^^^ (key q false b * units bs)) 6)).testBit _ = _
  rw [repeated, Nat.testBit_xor, Nat.testBit_and, hm]
  have ht : (spread (word (key q true) bs ^^^ word (fun _ => key q false b) bs)
      6).testBit (64*i) = false := by
    refine clear fun j hj => ?_
    rw [Nat.testBit_xor, word_bit (small _ _) hi hj,
      word_bit (f := fun _ => key q false b) (fun _ => small _ _ _) hi hj, h]
    simp
  rw [ht]
  rfl

end Parity

end ConductorDescent.Census24.OddLabels
