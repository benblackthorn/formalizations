module

public import ConductorDescent.Applications.PentagonLayout

/-!
# Simultaneous integer evaluations

A packed integer depends linearly on its fields, without
a restriction on their size. Passing from one such integer
to a bitwise comparison requires the separate field bounds.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Grid Binary

variable {w n : ℕ} {f g : ℕ → ℕ}

theorem add_fields (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    pack w f n + pack w g n = pack w (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, pack, ← ih]
    rw [Nat.mul_add]
    omega

theorem mul_fields (x w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    x * pack w f n = pack w (fun i => x*f i) n := by
  induction n with
  | zero => exact Nat.mul_zero _
  | succ n ih =>
    rw [pack, pack, Nat.mul_add, ih, Nat.mul_left_comm x]

theorem sum_fields (w n : ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) :
    total (fun j => pack w (f j) n) m = pack w (fun i => total (fun j => f j i) m) n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => simpa only [pack, total, Nat.mul_zero, Nat.add_zero] using ih
  | succ m ih => rw [total, ih, add_fields]; rfl

private theorem xor_piece (x y a n : ℕ) :
    piece (x ^^^ y) a n = piece x a n ^^^ piece y a n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [piece, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor]
  cases decide (i < n) <;> rfl

theorem xor_fields (hw : 0 < w) (hf : ∀ j < n, f j < 2^w) (hg : ∀ j < n, g j < 2^w) :
    pack w f n ^^^ pack w g n = pack w (fun i => f i ^^^ g i) n := by
  rw [← pack_piece hw (Nat.xor_lt_two_pow (pack_lt hw hf) (pack_lt hw hg))]
  exact pack_congr fun i hi => by rw [xor_piece, piece_pack hw hf hi, piece_pack hw hg hi]

end ConductorDescent.Pentagon.Quarter
