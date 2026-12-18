module

public import ConductorDescent.Statements.OnePrime
import Mathlib.Tactic.Linarith

/-!
# Capacity in the primary range

Work over the integers until the last comparison. Dividing the completed
length by the least prime gives a remainder term of known sign, hence a
strict bound on the number of unreserved cycles.
-/

public section

namespace ConductorDescent

/-- The interval includes five whole cycles above forty. -/
theorem five_cycles_in_range :
  ∀ p : ℕ, p.Prime → 40 < p → InPrimaryRange p (5 * p) := by
  intro p pp hp
  unfold InPrimaryRange
  push_cast
  have h : (40 : ℤ) < p := by exact_mod_cast hp
  have pos : (0 : ℤ) < p := by exact_mod_cast pp.pos
  nlinarith only [mul_pos (sub_pos.mpr h) (sq_pos_of_pos pos)]

/-- The splitting threshold is not reached anywhere in this range. -/
theorem InPrimaryRange.short {p H : ℕ} (small : InPrimaryRange p H) (lo : 11 ≤ p) :
    2 * H < p ^ 2 := by
  have pos : (0 : ℤ) < p := by omega
  have far : 4 * (p : ℤ) < (p : ℤ) ^ 2 := by
    nlinarith only [mul_pos pos (show (0 : ℤ) < p - 4 by omega)]
  by_contra! bad
  have big : (p : ℤ) ^ 2 ≤ 2 * H := by exact_mod_cast bad
  have h : (p : ℤ) < (H : ℤ) - p := by omega
  have e := mul_lt_mul_of_pos_left h (sq_pos_of_pos pos)
  apply not_lt.mpr _ small
  rw [pow_succ]
  exact le_trans e.le (mul_le_mul_of_nonneg_right big (by omega))

/-- Slack after setting aside the two corrections in each lag. -/
theorem primary_slack :
  ∀ p H : ℕ, 11 ≤ p → p ≤ H → InPrimaryRange p H →
    let b : ℤ := ↑(H / p)
    let d : ℤ := ↑(H % p)
    let c := (p : ℤ) - 2 * b * (b - 1)
    2 * H < p ^ 2 ∧ 1 ≤ c ∧ 2 * (2 * b - 1) * d < c * p := by
  intro p H lo low small b d c
  refine ⟨small.short lo, ?_⟩
  have pos : (0 : ℤ) < p := by omega
  have hb : 1 ≤ b := by
    have := Nat.div_pos low (by omega)
    unfold b
    omega
  have hd : 0 ≤ d := Int.natCast_nonneg _
  have split : (H : ℤ) = b * p + d := by
    unfold b d
    exact_mod_cast (Nat.div_add_mod' H p).symm
  unfold InPrimaryRange at small
  rw [split] at small
  have slack : 2 * (2 * b - 1) * d < c * p := by
    apply lt_of_mul_lt_mul_right _ pos.le
    unfold c
    nlinarith only [small, sq_nonneg d]
  have positive : 0 < c * (p : ℤ) :=
    lt_of_le_of_lt (mul_nonneg (by omega) hd) slack
  exact ⟨Int.add_one_le_iff.mpr (pos_of_mul_pos_left positive pos.le), slack⟩

/-- Compare the integral count with its rational relaxation. -/
theorem capacity_bound :
  ∀ p H : ℕ, 11 ≤ p → p ≤ H → InPrimaryRange p H →
    let b : ℚ := ↑(H / p)
    let v := (H : ℚ) / p
    (2 * b - 2) * ((H : ℚ) - 2) ≤ (2 * v - 2) * ((H : ℚ) - 2) ∧
    (2 * v - 2) * ((H : ℚ) - 2) < (p : ℚ) ^ 2 - 4 * (v - 1) := by
  intro p H lo low small b v
  have pos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have le : b ≤ v := by
    unfold b v
    apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self H p
  constructor
  · have large : (2 : ℚ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
    exact mul_le_mul_of_nonneg_right (by linarith only [le]) (sub_nonneg.mpr large)
  have hs : 2 * (H : ℚ) * ((H : ℚ) - p) < (p : ℚ) ^ 3 := by
    unfold InPrimaryRange at small
    exact_mod_cast small
  have cancel : v * p = (H : ℚ) := div_mul_cancel₀ _ pos.ne'
  apply lt_of_mul_lt_mul_right _ pos.le
  linear_combination hs + (2 * (H : ℚ)) * cancel

end ConductorDescent
