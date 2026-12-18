module

public import ConductorDescent.Applications.PentagonReadback
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Parallel integer linear combinations

In a linear combination the intermediate entries may have either
sign. Only the last entries must fit in the allotted space before
we read them as ordinary binary fields.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

open Finset Pentagon.Binary

/-- Each of the first n coefficients has w binary places. -/
@[expose] def word (n w : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, (2 : ℤ)^(i*w) * f i

/-- The low bit of each field. -/
@[expose] def stripe (n w : ℕ) := ((1 <<< (n*w))-1) / ((1 <<< w)-1)

/-- A coefficient vector can be read back without interference. -/
@[expose] def fits (n w : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i < n, 0 ≤ f i ∧ f i < (2 : ℤ)^w

variable {n w i j : ℕ} {f g : ℕ → ℤ}

theorem word_congr (h : ∀ i < n, f i = g i) : word n w f = word n w g :=
  sum_congr rfl fun i hi => congrArg (_ * ·) (h i (mem_range.mp hi))

theorem plus (n w : ℕ) (f g : ℕ → ℤ) :
    word n w f + word n w g = word n w (fun i => f i + g i) := by
  simp only [word,mul_add,sum_add_distrib]

theorem minus (n w : ℕ) (f g : ℕ → ℤ) :
    word n w f - word n w g = word n w (fun i => f i - g i) := by
  simp only [word,mul_sub,sum_sub_distrib]

theorem times (n w : ℕ) (f : ℕ → ℤ) (c : ℤ) :
    c * word n w f = word n w (fun i => c * f i) := by
  rw [word,word,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem total (n w m : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ range m, word n w (f j)) = word n w (fun i => ∑ j ∈ range m, f j i) := by
  simp only [word,mul_sum]
  exact sum_comm

private theorem rep (n w : ℕ) :
    (2^w - 1) * pack w (fun _ => 1) n + 1 = 2^(n*w) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,mul_one,mul_add,add_right_comm,ih,Nat.succ_mul,pow_add]
    have h : 2^w - 1 + 1 = 2^w := Nat.sub_add_cancel (Nat.two_pow_pos _)
    exact (show 2^(n*w) + (2^w - 1) * 2^(n*w) = 2^(n*w) * (2^w - 1 + 1) by ring).trans
      (congrArg (2^(n*w) * ·) h)

theorem stripe_pack (n : ℕ) (hw : 0 < w) : stripe n w = pack w (fun _ => 1) n := by
  have ht : 0 < 2^w - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  simp only [stripe,Nat.shiftLeft_eq,one_mul,← rep n w,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ ht

private theorem cast (f : ℕ → ℕ) (n w : ℕ) :
    (pack w f n : ℤ) = word n w (fun i => f i) := by
  induction n with
  | zero => simp [word,pack]
  | succ n ih => rw [pack,Nat.cast_add,ih,word,word,sum_range_succ,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat]

theorem stripe_word (n : ℕ) (hw : 0 < w) :
    (stripe n w : ℤ) = word n w (fun _ => 1) := by
  rw [stripe_pack n hw,cast]
  simp

theorem as_pack (hf : fits n w f) :
    word n w f = pack w (fun i => (f i).toNat) n := by
  rw [cast]
  exact word_congr fun i hi => (Int.toNat_of_nonneg (hf i hi).1).symm

theorem natural (hf : fits n w f) : 0 ≤ word n w f := by
  rw [as_pack hf]
  exact Int.natCast_nonneg _

theorem read (hf : fits n w f) (hw : 0 < w) (hi : i < n) :
    piece (word n w f).toNat (i*w) w = (f i).toNat := by
  rw [as_pack hf, Int.toNat_natCast]
  apply piece_pack hw _ hi
  intro j hj
  exact (Int.toNat_lt (hf j hj).1).mpr (by simpa using (hf j hj).2)

theorem bit (hf : fits n w f) (hi : i < n) (hj : j < w) :
    (word n w f).toNat.testBit (i*w+j) = (f i).toNat.testBit j := by
  rw [← read hf (by omega) hi,piece,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    decide_eq_true hj,Bool.true_and]

end ConductorDescent.NineMotion.Middle.Lanes
