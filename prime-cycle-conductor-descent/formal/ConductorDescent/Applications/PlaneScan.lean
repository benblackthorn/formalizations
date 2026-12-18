module

public import ConductorDescent.Applications.PlaneMasks

/-!
# Packing and sparse traversal

A packed index can realize any prescribed four digits. The binary
subdivision skips an interval only when all its bits are zero.
-/

public section

namespace ConductorDescent.Plane

theorem packing {f : ℕ → ℕ} (h : ∀ i < 4, f i < 10) :
    pack f < 10000 ∧ ∀ i < 4, digit (pack f) i = f i := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  unfold digit pack
  refine ⟨by omega, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [show 10 ^ 0 = 1 by decide]; omega
  · rw [show 10 ^ 1 = 10 by decide]; omega
  · rw [show 10 ^ 2 = 100 by decide]; omega
  rw [show 10 ^ 3 = 1000 by decide]
  omega

theorem scan_at {p : ℕ → Bool} {a m t n : ℕ} (h : scan p a m n = true)
    (ht : t < 2 ^ n) (hm : m.testBit t = true) : p (a + t) = true := by
  induction n generalizing a m t with
  | zero =>
    rw [Nat.pow_zero] at ht
    obtain rfl : t = 0 := by omega
    rw [scan, Bool.or_eq_true, beq_iff_eq] at h
    exact h.resolve_left (fun e => by
      have := congrArg (fun k : ℕ => k.testBit 0) e
      simp only [Nat.testBit_and, hm, Nat.zero_testBit] at this
      contradiction)
  | succ n ih =>
    rw [scan, Bool.or_eq_true, beq_iff_eq] at h
    have he := h.resolve_left (fun e => by rw [e, Nat.zero_testBit] at hm; contradiction)
    rw [Bool.and_eq_true] at he
    by_cases hl : t < 2 ^ n
    · exact ih he.1 hl (by rw [Nat.testBit_and, hm, Nat.testBit_two_pow_sub_one,
        decide_eq_true hl, Bool.and_self])
    rw [Nat.pow_succ] at ht
    have hbit : (m >>> (2 ^ n)).testBit (t - 2 ^ n) = true := by
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_gt hl), hm]
    rw [show a + t = a + 2 ^ n + (t - 2 ^ n) by omega]
    exact ih he.2 (by omega) hbit

theorem scan_index {p : ℕ → Bool} {m t : ℕ} (h : scan p 0 m 14 = true)
    (ht : t < 10000) (hm : m.testBit t = true) : p t = true := by
  simpa only [Nat.zero_add] using scan_at h (Nat.lt_trans ht (by decide)) hm

end ConductorDescent.Plane
