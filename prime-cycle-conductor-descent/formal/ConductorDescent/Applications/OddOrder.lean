module

public import ConductorDescent.Applications.OddColumns

/-!
# Comparing binary words simultaneously

The most recent differing bit controls the comparison.
Appending high bits therefore gives lexicographic order with
the high part as primary key.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Integer represented by the first n bits, least significant bit first. -/
@[expose]
def rank (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rank f n + if f n then 2 ^ n else 0

/-- Simultaneous strict comparison of the two n-bit words. -/
@[expose]
def gt (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => choose (f n ^^^ g n) (f n) (gt f g n)

variable {f g : ℕ → Bool} {n i : ℕ}

theorem rank_bound (f : ℕ → Bool) (n : ℕ) : rank f n < 2 ^ n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [rank, pow_succ]
    split <;> omega

theorem rank_split (f : ℕ → Bool) (n m : ℕ) :
    rank f (n + m) = rank f n + 2 ^ n * rank (fun j => f (n + j)) m := by
  induction m with
  | zero => simp [rank]
  | succ m ih =>
    rw [Nat.add_succ, rank, ih, rank, Nat.mul_add, Nat.add_assoc, Nat.pow_add]
    split <;> simp

theorem rank_high {n m : ℕ} (h : rank f (n + m) ≤ rank g (n + m)) :
    rank (fun j => f (n + j)) m ≤ rank (fun j => g (n + j)) m := by
  rw [rank_split, rank_split] at h
  have hb := rank_bound g n
  by_contra! hx
  have he := Nat.mul_le_mul_left (2 ^ n) hx
  rw [Nat.mul_succ] at he
  omega

theorem gt_bit {F G : ℕ → ℕ} (hi : i < width) :
    (gt F G n).testBit i = true ↔
      rank (fun j => (G j).testBit i) n < rank (fun j => (F j).testBit i) n := by
  induction n with
  | zero => simp [gt, rank]
  | succ n ih =>
    have hb := rank_bound (fun j => (F j).testBit i) n
    have hc := rank_bound (fun j => (G j).testBit i) n
    rw [gt, choose_bit hi, Nat.testBit_xor, rank, rank]
    cases (F n).testBit i <;> cases (G n).testBit i <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false, ih, true_iff, false_iff, Nat.add_lt_add_iff_right] <;> omega

end ConductorDescent.OddCatalog
