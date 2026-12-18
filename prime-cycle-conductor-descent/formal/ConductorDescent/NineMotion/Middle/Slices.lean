module

public import ConductorDescent.NineMotion.Middle.Signed
import Mathlib.Tactic.Positivity

/-!
# Reading part of each entry

A single shift and a repeated mask select the same interval
of bits in every field. We use these intervals for coordinates
of a key and for the endpoints of boxes.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Lanes

open Pentagon.Binary

variable {n w i j b k : ℕ}

/-- Extract k bits starting at b in each entry. -/
@[expose] def cut (n w z b k : ℕ) : ℕ :=
  (z >>> b) &&& (stripe n w * ((1 <<< k)-1))

/-- A field in position i, shortened to the low k bits. -/
@[expose] def cell (w z k i : ℕ) : ℕ := piece z (i*w) k

theorem cell_lt (w z k i : ℕ) : cell w z k i < 2^k := piece_lt _ _ _

theorem cell_bit (w z i : ℕ) (h : j < k) :
    (cell w z k i).testBit j = z.testBit (i*w+j) := by
  rw [cell,piece,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true h,Bool.true_and]

theorem slice_cell (z : ℕ) (he : b+k ≤ j) :
    piece (cell w z j i) b k = piece z (i*w+b) k := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [piece,piece,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight]
  by_cases ht : t < k
  · rw [cell_bit _ _ _ (show b+t<j by omega),Nat.add_assoc]
  rw [decide_eq_false ht,Bool.false_and,Bool.false_and]

private theorem lower (hk : k ≤ w) :
    fits n w (fun _ => (2:ℤ)^k-1) := by
  have hh : (2:ℤ)^k ≤ 2^w := pow_le_pow_right₀ (by decide) hk
  have := one_le_pow₀ (n := k) (show (1:ℤ) ≤ 2 by decide)
  intro _ _
  dsimp
  omega

private theorem band (n : ℕ) (hw : 0 < w) (k : ℕ) :
    stripe n w * ((1 <<< k)-1) = (word n w (fun _ => (2:ℤ)^k-1)).toNat := by
  have he : (2:ℤ)^k - 1 = ↑((2:ℕ)^k - 1) := by
    rw [Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have ha := times n w (fun _ => 1) ((2:ℤ)^k-1)
  simp only [mul_one, ← stripe_word n hw] at ha
  rw [← ha,he,← Nat.cast_mul,Int.toNat_natCast,Nat.shiftLeft_eq,one_mul,Nat.mul_comm]

theorem cut_word (hw : 0 < w) (z b : ℕ) (hk : k ≤ w) :
    (cut n w z b k : ℤ) = word n w (fun i => piece z (i*w+b) k) := by
  have ht : fits n w (fun i => piece z (i*w+b) k) := by
    intro i _
    have ha := (piece_lt z (i*w+b) k).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hk)
    exact ⟨by simp, by dsimp; exact_mod_cast ha⟩
  suffices cut n w z b k = (word n w (fun i => piece z (i*w+b) k)).toNat by
    rw [this,Int.toNat_of_nonneg (natural ht)]
  rw [cut,band n hw]
  apply ext hw (Nat.and_le_right.trans_lt (short hw (lower hk))) (short hw ht)
  intro i hi j hj
  have he : (2:ℤ)^k - 1 = ↑((2:ℕ)^k - 1) := by
    rw [Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [Nat.testBit_and,bit (lower hk) hi hj,he,Int.toNat_natCast,Nat.testBit_two_pow_sub_one,
    bit ht hi hj,Int.toNat_natCast,piece,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,show b+(i*w+j)=i*w+b+j by omega,Bool.and_comm]

theorem low_word (hw : 0 < w) (z : ℕ) (hk : k ≤ w) :
    (cut n w z 0 k : ℤ) = word n w (fun i => cell w z k i) := by
  simpa only [Nat.add_zero,cell] using cut_word (n := n) hw z 0 hk

end ConductorDescent.NineMotion.Middle.Lanes
