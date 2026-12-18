module

public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Proportions of choices

A uniform upper bound on the proportions in one row of Pascal's triangle
persists in every later row. We need rows one and three.
-/

public section

namespace ConductorDescent.Further.Minors


theorem share {start scale cap : ℕ}
    (base : scale * start.choose (start / 2) ≤ cap * 2 ^ start)
    {c : ℕ} (lo : start ≤ c) (u : ℕ) :
    scale * c.choose u ≤ cap * 2 ^ c := by
  induction c, lo using Nat.le_induction generalizing u with
  | base => exact (Nat.mul_le_mul_left scale (Nat.choose_le_middle u start)).trans base
  | succ c _ ih =>
    rw [pow_succ, ← mul_assoc]
    cases u with
    | zero =>
      have t : (c+1).choose 0 = c.choose 0 := by simp
      rw [t]
      have := ih 0
      omega
    | succ u =>
      rw [Nat.choose_succ_succ, mul_add]
      have := ih u
      have := ih u.succ
      omega

theorem half_share {c : ℕ} (lo : 1 ≤ c) (u : ℕ) :
    2 * c.choose u ≤ 2 ^ c := by
  simpa using share (scale := 2) (cap := 1) (by decide) lo u

theorem three_eighths {c : ℕ} (lo : 3 ≤ c) (u : ℕ) :
    8 * c.choose u ≤ 3 * 2 ^ c :=
  share (by decide) lo u

end ConductorDescent.Further.Minors
