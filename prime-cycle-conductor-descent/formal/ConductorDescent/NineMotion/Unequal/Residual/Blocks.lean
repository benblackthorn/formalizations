module

public import ConductorDescent.NineMotion.Unequal.Residual.Screen

/-!
# Lag blocks in the smaller-product test

Each block has one bit per retained position. We read the
highest lag in the lowest block and collapse all blocks in
five successive folds.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

variable {n i t x : ℕ}

/-- Row i of the block for lag t. -/
@[expose]
def slot (t i : ℕ) := (28-t)*1381+i

private theorem packed {f : ℕ → ℕ} (hi : i < 1381) (ht : t < n) :
    (pack f n).testBit ((n-(t+1))*1381+i) = (f t).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
    · have hh : (n+1-(t+1))*1381+i ≥ 1381 := by omega
      rw [decide_eq_false (Nat.not_lt.mpr hh), Bool.and_false, Bool.false_or,
        decide_eq_true hh, Bool.true_and,
        show (n+1-(t+1))*1381+i-1381 = (n-(t+1))*1381+i by omega]
      exact ih h
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add, decide_eq_true hi, Bool.and_true,
      decide_eq_false (Nat.not_le.mpr hi), Bool.false_and, Bool.or_false]

theorem pack_bit {f : ℕ → ℕ} (hi : i < 1381) (ht : t < 29) :
    (pack f 29).testBit (slot t i) = (f t).testBit i := by
  rw [slot, show 28-t = 29-(t+1) by omega, packed hi ht]

private theorem collapsed (h : (collapse x n).testBit i = true) :
    ∃ t < 2 ^ n, x.testBit (t*1381+i) = true := by
  induction n generalizing x with
  | zero => exact ⟨0, by decide, by simpa only [Nat.zero_mul, Nat.zero_add, collapse] using h⟩
  | succ n ih =>
    rw [collapse] at h
    obtain ⟨t, ht, he⟩ := ih h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_shiftRight] at he
    rw [pow_succ]
    rcases he with he | he
    · exact ⟨t, by omega, he.1⟩
    refine ⟨2^n+t, by omega, ?_⟩
    rwa [show (2^n+t)*1381+i = 2^n*1381+(t*1381+i) by omega]

theorem deficit_hit {s : List ℕ} (h : (collapse (deficit s) 5).testBit i = true) :
    ∃ t < 29, (deficit s).testBit (slot t i) = true := by
  obtain ⟨j, _, hj⟩ := collapsed h
  have hl : j < 29 := by
    by_contra! hh
    have hu : ¬ j*1381+i < 40049 := by omega
    simp only [deficit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      outside_bit, hu, false_and, and_false, or_self] at hj
  refine ⟨28-j, by omega, ?_⟩
  rwa [slot, show 28-(28-j) = j by omega]

end ConductorDescent.NineMotion.Unequal
