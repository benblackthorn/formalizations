module

public import ConductorDescent.Further.AtFortyFour.Lifts.Evaluation

/-!
# Rows of coefficients for products of linear forms
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift.Pack

open Finset

/-- Concatenate the low w bits of n words, first word at the low end. -/
@[expose]
def stack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stack w f n ||| ((f n % 2^w) <<< (w*n))

theorem stack_clear (w : ℕ) (f : ℕ → ℕ) (n i : ℕ) (hi : w*n ≤ i) :
    (stack w f n).testBit i = false := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [Nat.mul_succ] at hi
    rw [stack, Nat.testBit_or, ih (by omega), Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, decide_eq_false (by omega : ¬i-w*n < w)]
    simp

theorem stack_at (f : ℕ → ℕ) {w n i j : ℕ} (hi : i < n) (hj : j < w) :
    (stack w f n).testBit (w*i+j) = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stack, Nat.testBit_or, Nat.testBit_shiftLeft]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · rw [stack_clear _ _ _ _ (by omega), Nat.testBit_mod_two_pow, Nat.add_sub_cancel_left]
      simp [hj]
    have e := Nat.mul_le_mul_left w lt
    rw [Nat.mul_succ] at e
    rw [ih lt, decide_eq_false (by omega : ¬w*i+j ≥ w*n)]
    simp

/-- Concatenate the first `w` entries of each of `n` columns, with the first column at the low
end. -/
@[expose]
def concat (w n : ℕ) (f : ℕ → Pack) : Pack :=
  ⟨stack w (fun i => (f i).pos) n, stack w (fun i => (f i).neg) n⟩

theorem read_concat (f : ℕ → Pack) {w n i j : ℕ} (hi : i < n) (hj : j < w) :
    (concat w n f).read (w*i+j) = (f i).read j := by
  simp only [read, concat, stack_at _ hi hj]

/-- The outer product of the first 32 entries of each column, stored in row order. -/
@[expose]
def outer (x y : Pack) : Pack := concat 32 32 (fun i => scale (x.read i) y)

theorem read_outer (x y : Pack) {i j : ℕ} (hi : i < 32) (hj : j < 32) :
    (outer x y).read (32*i+j) = x.read i * y.read j := by
  rw [outer, read_concat _ hi hj, read_scale]

theorem eval_outer (u : ℕ → ZMod 3) (x y : Pack) :
    (Reader.matrix u).val (outer x y) =
      (Reader.linear 32 u).val x * (Reader.linear 32 u).val y := by
  simp only [Reader.matrix, Reader.linear]
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [read_outer x y (mem_range.mp hi) (mem_range.mp hj)]
  ring

end Lift.Pack

end ConductorDescent.FortyFour
