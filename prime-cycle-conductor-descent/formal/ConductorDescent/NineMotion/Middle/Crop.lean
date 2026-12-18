module

public import ConductorDescent.NineMotion.Middle.Transpose
public import ConductorDescent.NineMotion.Middle.Weighted

/-!
# Comparing all five-element partners with one upper bound

Discard the nine low bits on each side of the inequality.
Boundary cases may then survive, but no possible partner
is lost. Only the nine remaining bit columns are needed.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Rows

open Pairs Lanes

/-- Every valid partner position for row i, in transposed order. -/
@[expose] def all (i : ℕ) := transpose (stripe (length i) 18) 0 18

/-- Bit 9 + j of score k for each partner of row i. -/
@[expose] def plane (i k j : ℕ) := OddCatalog.small (fun t => OddCatalog.small (fun b =>
  transpose (weighted i t) (9+b) 18) j) k

/-- Compare the first n bits at every position. -/
@[expose] def compareBits (i k b : ℕ) : ℕ → ℕ
  | 0 => all i
  | n+1 =>
    let x := all i ^^^ plane i k n
    let y := compareBits i k b n
    if b.testBit n then x ||| y else x &&& y

/-- Select partners whose upper nine bits of score k give a value at most b. -/
@[expose] def within (i k b : ℕ) := if b < 512 then
    OddCatalog.small (fun t => OddCatalog.small (fun u => OddCatalog.small (fun v =>
      compareBits i t (8*u+v) 9) (b%8)) (b/8)) k
  else all i

variable {i k j a b : ℕ}

theorem all_bit (ha : a < length i) : (all i).testBit (position a) = true := by
  have hs : a < 54000 := by unfold length at ha; split at ha <;> omega
  rw [all,transpose_bit hs (by decide),Nat.add_zero,one (by decide) ha]

theorem plane_bit (h : sorted i) (hi : i < 183) (hk : k < 28)
    (ha : a < length i) (hj : j < 9) :
    (plane i k j).testBit (position a) = ((sample i k a).toNat >>> 9).testBit j := by
  have hs : a < 54000 := by unfold length at ha; split at ha <;> omega
  rw [plane,OddCatalog.small_eq,OddCatalog.small_eq,transpose_bit hs (by omega),
    weighted_word,
    bit (h.occupies hi hk) ha (by omega : 9+j < 18),Nat.testBit_shiftRight]

private theorem compare_step (x y n : ℕ) :
    x % 2^(n+1) ≤ y % 2^(n+1) ↔
      if y.testBit n then ¬ x.testBit n = true ∨ x % 2^n ≤ y % 2^n
      else ¬ x.testBit n = true ∧ x % 2^n ≤ y % 2^n := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos n)
  have hy := Nat.mod_lt y (Nat.two_pow_pos n)
  rw [Nat.mod_pow_succ,Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  have h₁ : x / 2^n % 2 = 0 ∨ x / 2^n % 2 = 1 := by omega
  have h₂ : y / 2^n % 2 = 0 ∨ y / 2^n % 2 = 1 := by omega
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    simp [h₁,h₂] <;> omega

private theorem compare_bit (h : sorted i) (hi : i < 183) (hk : k < 28)
    (ha : a < length i) (b n : ℕ) (hn : n ≤ 9) :
    (compareBits i k b n).testBit (position a) = true ↔
      ((sample i k a).toNat >>> 9) % 2^n ≤ b % 2^n := by
  induction n with
  | zero => simp [compareBits,all_bit ha,Nat.mod_one]
  | succ n ih =>
    rw [compareBits,compare_step]
    split <;> simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,all_bit ha,
      Bool.true_xor,plane_bit h hi hk ha (by omega : n < 9),Bool.or_eq_true,
      Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ih (by omega)]

theorem within_bit (h : sorted i) (hi : i < 183) (hk : k < 28)
    (ha : a < length i) (he : sample i k a ≤ b) :
    (within i k (b >>> 9)).testBit (position a) = true := by
  rw [within]
  split
  · rename_i hb
    rw [OddCatalog.small_eq,OddCatalog.small_eq,OddCatalog.small_eq,Nat.div_add_mod,
      compare_bit h hi hk ha _ _ le_rfl,Nat.mod_eq_of_lt (show b >>> 9 < 2^9 from hb)]
    have hr := h.range hi hk ha
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
    omega
  exact all_bit ha

end ConductorDescent.NineMotion.Middle.Rows
