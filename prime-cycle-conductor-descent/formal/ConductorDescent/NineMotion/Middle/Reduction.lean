module

public import ConductorDescent.NineMotion.Middle.Reading
import Mathlib.Tactic.Positivity

/-!
# Reduction modulo 59 in parallel

For 0 ≤ x < 2^26, the upper half of 72796056 x is
the quotient by 59. Indeed 72796056 × 59 = 2^32 + 8,
and the extra 8x cannot push a remainder across a
multiple of 2^32.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes Finset

/-- Mask for the low 32 bits of each of the n fields of width 64. -/
@[expose] def halves (n : ℕ) := stripe n 64 * (2^32-1)

/-- Reduce entries below 2^26 modulo 59 in their 64-bit fields. -/
@[expose] def reduce (n x : ℕ) :=
  x - 59 * (((72796056 * x) >>> 32) &&& halves n)

variable {n i j : ℕ} {f : ℕ → ℤ}

private theorem window (hi : i < n) (hj : j < 64) :
    (halves n).testBit (i*64+j) = decide (j < 32) := by
  have hf : fits n 64 (fun _ => (↑(2^32-1 : ℕ) : ℤ)) :=
    fun _ _ => by dsimp only; decide
  have h := bit hf hi hj
  have he : (halves n : ℤ) = word n 64 (fun _ => (↑(2^32-1 : ℕ) : ℤ)) := by
    rw [halves,mul_comm,Nat.cast_mul,stripe_word _ (by decide),times]
    exact word_congr fun _ _ => mul_one _
  rw [← he,Int.toNat_natCast,Int.toNat_natCast,Nat.testBit_two_pow_sub_one] at h
  exact h

private theorem upper_word (hf : fits n 64 f) :
    (↑(((word n 64 f).toNat >>> 32) &&& halves n) : ℤ) =
      word n 64 (fun i => f i / 2^32) := by
  have hq : fits n 64 (fun i => f i / 2^32) := by
    intro a ha
    have := hf a ha
    dsimp only
    omega
  have hh : halves n < 2^(n*64) := by
    have h : fits n 64 (fun _ => (↑(2^32-1 : ℕ) : ℤ)*1) :=
      fun _ _ => by dsimp only; decide
    have ht := short (by decide) h
    rw [← times,← stripe_word _ (by decide),← Nat.cast_mul,Int.toNat_natCast,mul_comm] at ht
    exact ht
  suffices he : (word n 64 f).toNat >>> 32 &&& halves n =
      (word n 64 (fun i => f i / 2^32)).toNat by
    rw [he,Int.toNat_of_nonneg (natural hq)]
  apply Lanes.ext (by decide) (Nat.and_le_right.trans_lt hh) (short (by decide) hq)
  intro a ha b hb
  have ht := hf a ha
  rw [Nat.testBit_and,window ha hb,bit hq ha hb]
  by_cases hl : b < 32
  · have hdiv : (f a / 2^32).toNat = (f a).toNat >>> 32 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [decide_eq_true hl,Bool.and_true,Nat.testBit_shiftRight,
      show 32+(a*64+b) = a*64+(32+b) by omega,bit hf ha (by omega : 32+b < 64),
      hdiv,Nat.testBit_shiftRight]
  rw [decide_eq_false hl,Bool.and_false]
  exact (Nat.testBit_lt_two_pow (show (f a / 2^32).toNat < 2^b from
    lt_of_lt_of_le (by omega : (f a / 2^32).toNat < 2^32)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem reduced (hf : ∀ i < n, 0 ≤ f i ∧ f i < 2^26) :
    (reduce n (word n 64 f).toNat : ℤ) = word n 64 (fun i => f i % 59) := by
  have h : fits n 64 f := fun a ha => by have := hf a ha; omega
  have hm : fits n 64 (fun i => 72796056 * f i) := by
    intro a ha
    have := hf a ha
    dsimp only
    omega
  have hu := upper_word hm
  have he : 72796056 * word n 64 f = ↑(72796056 * (word n 64 f).toNat : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (natural h)]
  rw [← times,he,Int.toNat_natCast] at hu
  rw [reduce,Int.ofNat_sub]
  · rw [Int.toNat_of_nonneg (natural h),Nat.cast_mul,Nat.cast_ofNat,hu,times,minus]
    refine word_congr fun a ha => ?_
    have := hf a ha
    omega
  have hp : 0 ≤ word n 64 f - 59 * word n 64 (fun i => 72796056 * f i / 2^32) := by
    rw [times,minus,word]
    refine sum_nonneg fun a ha => mul_nonneg (by positivity) ?_
    have := hf a (Finset.mem_range.mp ha)
    omega
  rw [← hu] at hp
  omega

end ConductorDescent.NineMotion.Middle.Square
