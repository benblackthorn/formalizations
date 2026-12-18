module

public import ConductorDescent.Applications.DilationTests
public import Mathlib.Data.Finset.Basic

/-!
# Reading the dilation masks

The two signs of each centered residue are represented by shifts
on either side of q. Two such shifts give a bit at the integer
sum with the fixed offset 2q.
-/

public section

namespace ConductorDescent.Dilation

theorem short_hit {q i n d : ℕ} (h : (short q i n).testBit d = true) :
    0 < d ∧ d ≤ n ∧ 4 * size q (d * i) < q := by
  induction n with
  | zero => simp [short] at h
  | succ n ih =>
    rw [short, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨hd, hl, ht⟩ := ih h
      exact ⟨hd, by omega, ht⟩
    split at h
    · next hs =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact ⟨by omega, by omega, h ▸ hs⟩
    rw [Nat.zero_testBit] at h
    contradiction

private theorem shift_hit {M k n : ℕ} (h : M.testBit n = true) :
    (M <<< k).testBit (n + k) = true := by
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : n + k ≥ k),
    Nat.add_sub_cancel, h, Bool.true_and]

private theorem signed_hit {M q n : ℕ} {x : ℤ} (h : M.testBit n = true)
    (hx : x.natAbs ≤ q) :
    (shifted q x.natAbs M).testBit (n + (q + x).toNat) = true := by
  rw [shifted, Nat.testBit_or, Bool.or_eq_true]
  by_cases he : x < 0
  · left
    rw [show (q + x).toNat = q - x.natAbs by omega]
    exact shift_hit h
  right
  rw [show (q + x).toNat = q + x.natAbs by omega]
  exact shift_hit h

theorem half_bound (q i : ℕ) (hq : 0 < q) : 2 * size q i ≤ q := by
  unfold size
  have := Nat.mod_lt i hq
  omega

/-- The permitted absolute values for a multiplier and a support. -/
@[expose]
def Admits (q d : ℕ) (T : Finset ℕ) (x : ℤ) : Prop :=
  x = 0 ∨ ∃ i ∈ T, x.natAbs = size q (d * i)

theorem Admits.bound {q d : ℕ} {T : Finset ℕ} {x : ℤ}
    (h : Admits q d T x) (hq : 0 < q) : 2 * x.natAbs ≤ q := by
  rcases h with rfl | ⟨i, _, he⟩
  · simp
  rw [he]
  exact half_bound _ _ hq

private theorem step_hit {q a b c d M n : ℕ} {x : ℤ} (hq : 0 < q)
    (h : M.testBit n = true) (hx : Admits q d {1, a, b, c} x) :
    (step q (size q d) (size q (d * a)) (size q (d * b)) (size q (d * c)) M).testBit
      (n + (q + x).toNat) = true := by
  have hb := hx.bound hq
  have hs := signed_hit (q := q) (x := x) h (by omega)
  simp only [step, Nat.testBit_or, Bool.or_eq_true]
  rcases hx with rfl | ⟨i, hi, he⟩
  · simp only [Int.add_zero, Int.toNat_natCast]
    exact Or.inl (Or.inl (Or.inl (Or.inl (shift_hit h))))
  rw [he] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [Nat.mul_one] at hs
    exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
  · exact Or.inl (Or.inl (Or.inr hs))
  · exact Or.inl (Or.inr hs)
  exact Or.inr hs

/-- Each pair of admitted integers contributes its ordinary sum. -/
theorem sum_hit {q a b c d : ℕ} {x y : ℤ} (hq : 0 < q)
    (hx : Admits q d {1, a, b, c} x) (hy : Admits q d {1, a, b, c} y) :
    (sums q a b c d).testBit (2 * (q : ℤ) + x + y).toNat = true := by
  have h₁ := hx.bound hq
  have h₂ := hy.bound hq
  have h := step_hit hq (step_hit hq (by decide : (1 : ℕ).testBit 0 = true) hx) hy
  rw [show (2 * (q : ℤ) + x + y).toNat = 0 + (q + x).toNat + (q + y).toNat by omega]
  exact h

end ConductorDescent.Dilation
