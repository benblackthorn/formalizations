module

public import ConductorDescent.Further.Matrix.Laplace
import Mathlib.Tactic.Linarith

/-!
# One and two mixed rows

The one-term expansions admit a direct parity argument. With two mixed
rows, the only remaining case uses one row on each side.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {d : ℤ} {l c : ℕ}


theorem Split.single (h : Split d (l+1) 1) (odd : ¬Even d) (lo : 1 ≤ l) :
    d.natAbs ≤ (2 * 2 ^ l - 1) * (2 ^ l - 1) := by
  obtain ⟨a, b, u, v, hu, hv, hc, f⟩ := h
  have t := f.one_odd odd (by omega) (by omega)
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
  · rw [show a = l+1 by omega, show b = l by omega, pow_succ 2 l, mul_comm (2 ^ l) 2] at t
    simpa using t
  · rw [show a = l by omega, show b = l+1 by omega, pow_succ 2 l, mul_comm (2 ^ l) 2] at t
    simpa [mul_comm] using t

theorem Split.two (h : Split d (l+1) 2) :
    d.natAbs ≤ (2 ^ l) ^ 2 ∨ Factors d 2 l l := by
  obtain ⟨a, b, u, v, hu, hv, hc, f⟩ := h
  by_cases eq : u = 1
  · right
    rwa [eq, show a = l by omega, show b = l by omega] at f
  have count : Nat.choose 2 u = 1 := by
    rcases (show u = 0 ∨ u = 2 by omega) with rfl | rfl <;> decide
  have t := f.size
  left
  rwa [count, one_mul, show a+b = l+l by omega, pow_add, ← sq] at t

theorem bound_eq (l : ℕ) :
    comparisonBound (l+2) = (2 ^ l) ^ 2 + (2 ^ l - 1) ^ 2 := by
  simp [comparisonBound]

theorem single_bound {m : ℕ} (hm : 1 ≤ m) :
    (2 * m - 1) * (m - 1) ≤ m ^ 2 + (m - 1) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [Nat.succ_sub_one, show 2 * j.succ - 1 = 2*j+1 by omega]
  nlinarith

theorem many_bound {m : ℕ} (hm : 4 ≤ m) :
    3 * m ^ 2 ≤ 2 * (m ^ 2 + (m - 1) ^ 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  nlinarith only [hm, Nat.mul_le_mul_left j (show 3 ≤ j by omega)]

end ConductorDescent.Further.Minors
