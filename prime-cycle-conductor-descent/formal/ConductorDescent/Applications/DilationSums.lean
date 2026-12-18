module

public import ConductorDescent.Applications.DilationBits

/-!
# Testing ordinary integer sums

Their absolute difference is below twice the odd modulus. A
nonzero multiple would show up as a common bit when the set
of sums is shifted by one modulus.
-/

public section

namespace ConductorDescent.Dilation

/-- A multiplier supplying a lift of all equalities of sums. -/
@[expose]
def Lifts (q : ℕ) (T : Finset ℕ) : Prop :=
  ∃ d, 0 < d ∧ d < q ∧ ∀ x y z w : ℤ,
    Admits q d T x → Admits q d T y → Admits q d T z → Admits q d T w →
    (q : ℤ) ∣ x + y - (z + w) → x + y = z + w

private theorem small_multiple {q : ℕ} (hq : 0 < q) {v : ℤ} (hv : (q : ℤ) ∣ v)
    (h₁ : -2 * (q : ℤ) < v) (h₂ : v < 2 * (q : ℤ)) :
    v = 0 ∨ v = q ∨ v = -(q : ℤ) := by
  obtain ⟨m, hm⟩ := hv
  have hb : -2 < m ∧ m < 2 := by
    constructor
    · by_contra h
      have := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp h) (by omega : (0 : ℤ) ≤ q)
      rw [Int.mul_neg, Int.mul_comm (q : ℤ) 2] at this
      omega
    by_contra h
    have := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp h) (by omega : (0 : ℤ) ≤ q)
    rw [Int.mul_comm (q : ℤ) 2] at this
    omega
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl <;> simp [hm]

private theorem separate {q M u v : ℕ} (h : M &&& (M <<< q) = 0)
    (hu : M.testBit u = true) (hv : M.testBit v = true) : u ≠ v + q := by
  intro he
  rw [he] at hu
  have ht := congrArg (fun z : ℕ => z.testBit (v + q)) h
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, hu, decide_eq_true (by omega : v + q ≥ q),
    Nat.add_sub_cancel, hv, Nat.zero_testBit] at ht
  contradiction

private theorem from_sums {q a b c d : ℕ} (hq : 0 < q) (ho : q % 2 = 1)
    (hd : 0 < d) (hl : d < q) (hs : sums q a b c d &&& (sums q a b c d <<< q) = 0) :
    Lifts q {1, a, b, c} := by
  refine ⟨d, hd, hl, fun x y z w hx hy hz hw he => ?_⟩
  have h₁ := sum_hit hq hx hy
  have h₂ := sum_hit hq hz hw
  have h₃ := separate hs h₁ h₂
  have h₄ := separate hs h₂ h₁
  have bx := hx.bound hq
  have by' := hy.bound hq
  have bz := hz.bound hq
  have bw := hw.bound hq
  have := small_multiple hq he (by omega) (by omega)
  omega

theorem from_search {q a b c n : ℕ} (ho : q % 2 = 1) (hn : n < q)
    (h : search q a b c n = true) : Lifts q {1, a, b, c} := by
  induction n with
  | zero => simp [search] at h
  | succ n ih =>
    rw [search, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (from_sums (by omega) ho (by omega) hn) (ih (by omega))

theorem from_short {q a b c : ℕ} (hq : 0 < q) (h : first q a b c ≠ 0) :
    Lifts q {1, a, b, c} := by
  obtain ⟨d, hd⟩ : ∃ d, (first q a b c).testBit d = true := by
    by_contra! hs
    exact h (Nat.eq_of_testBit_eq fun k => by
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (hs k))
  simp only [first, Nat.testBit_and, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨h₁, ha⟩, hb⟩, hc⟩ := hd
  obtain ⟨hpos, hle, ht⟩ := short_hit h₁
  have small {x : ℤ} (hx : Admits q d {1, a, b, c} x) : 4 * x.natAbs < q := by
    rcases hx with rfl | ⟨i, hi, hix⟩
    · simpa using hq
    rw [hix]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ht
    · exact (short_hit ha).2.2
    · exact (short_hit hb).2.2
    exact (short_hit hc).2.2
  refine ⟨d, hpos, by omega, fun x y z w hx hy hz hw he => ?_⟩
  have bx := small hx
  have by' := small hy
  have bz := small hz
  have bw := small hw
  have := small_multiple hq he (by omega) (by omega)
  omega

end ConductorDescent.Dilation
