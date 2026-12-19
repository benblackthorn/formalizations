module

public import WalshRank

import WCorrelation
import WGCircuit
import WGateExamples
import WMatrixExamples
import WSign
import WSolution

/-! # Concrete applications of the correlation and circuit results -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

open Gates

private theorem computes_or_rect (n : ℕ) [NeZero n] :
    Computes 2 1 1 (gate (fun i : Fin 2 =>
      if i = 0 then fun x _ : Word n => phase (x 0 = 1)
      else fun _ y : Word n => phase (y 0 = 1))) := by
  refine Computes.join (d := 0) _ le_rfl fun i => Computes.input ?_
  by_cases hi : i = 0
  · simpa [hi] using WalshRank.Verified.rectangle n (fun x => x 0 = 1) (fun _ => True)
  · simpa [hi] using WalshRank.Verified.rectangle n (fun _ => True) (fun y => y 0 = 1)

/-- For the constant rank-one predictor in dimension `⌈(1 / c) ^ 2⌉₊` chosen from the
existential constant `c`, both correlation bounds hold with the small-log clause active. -/
theorem correlation_applied :
    ∃ c : ℝ, 0 < c ∧
      let n : ℕ := ⌈(1 / c) ^ 2⌉₊
      1 ≤ n ∧ logSize 1 ≤ c * Real.sqrt n ∧
      |corr (fun _ _ : Word n => 1)| ≤ 2 * (2 : ℝ) ^ (-c * n / logSize 1 ^ 2) ∧
      |corr (fun _ _ : Word n => 1)| ≤ (2 : ℝ) ^ (-c * n / logSize 1 ^ 2) := by
  obtain ⟨c, hc, hcorr⟩ := WalshRank.Verified.correlation
  let n : ℕ := ⌈(1 / c) ^ 2⌉₊
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (pow_pos (div_pos zero_lt_one hc) 2)
  have hlog : logSize 1 ≤ c * Real.sqrt n := by
    have hsqrt : 1 / c ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (Nat.le_ceil _)
    rw [show logSize 1 = 1 by simp [logSize], mul_comm c]
    exact (div_le_iff₀ hc).mp hsqrt
  obtain ⟨hsign, hrank⟩ := constant_one_input n
  have hbound := hcorr n 1 (fun _ _ => 1) hn le_rfl hsign hrank
  exact ⟨c, hc, hn, hlog, hbound.1, hbound.2 hlog⟩

/-- The constant-one sign table on one bit satisfies the polynomial-rank advantage bound
at rank one and degree one. -/
theorem advantage_applied :
    ∃ c : ℝ, 0 < c ∧
      |hitRate (fun _ _ : Word 1 => 1) - 1 / 2| ≤
        (2 : ℝ) ^ (-c * 1 / ((1 + 1) * logSize 1) ^ 2) := by
  obtain ⟨c, hc, hadv⟩ := WalshRank.Verified.advantage
  obtain ⟨hsign, hrank⟩ := constant_one_input 1
  exact ⟨c, hc, by
    simpa only [Nat.cast_one] using
      hadv 1 1 1 (fun _ _ => 1) le_rfl le_rfl (by decide) hsign hrank⟩

/-- The OR of the row bit and the column bit satisfies the rank bound with
two inputs, depth one and one test per input. -/
theorem rank_applied :
    let children : (Fin 2 → Table 1) := fun i =>
      if i = 0 then fun x _ => phase (x 0 = 1) else fun _ y => phase (y 0 = 1)
    ∃ K : ℕ, 1 ≤ K ∧ IsSign (gate children) ∧ PRank (gate children) (2 ^ K) (1 / 3) := by
  intro children
  obtain ⟨K, hK, hrank⟩ := Verified.rank 1 le_rfl
  exact ⟨K, hK, by
    simpa using hrank 1 2 1 1 0 (gate children) le_rfl (by decide) le_rfl (computes_or_rect 1)⟩

/-- The depth-one OR of two one-bit rectangle leaves satisfies the weighted circuit bound
at fan-in two and one test per leaf. -/
theorem circuits_applied :
    let children : (Fin 2 → Table 1) := fun i =>
      if i = 0 then fun x _ => phase (x 0 = 1) else fun _ y => phase (y 0 = 1)
    ∃ c : ℝ, 0 < c ∧
      Weighted (gate children)
        (2 * (2 : ℝ) ^ (-c * 1 / (logSize 2 ^ (4 * 1 - 2) * logSize (2 * 1) ^ 2))) := by
  intro children
  obtain ⟨c, hc, hcirc⟩ := WalshRank.Verified.circuits 1 le_rfl
  exact ⟨c, hc, by
    simpa only [Nat.cast_one] using
      hcirc 1 2 1 (gate children) le_rfl (by decide) le_rfl (computes_or_rect 1)⟩

/-- The depth-one OR of two two-bit rectangle leaves satisfies both circuit rate bounds
at `t = 1` and linear fan-in `S = 2 ≤ 2 ^ 1`. -/
theorem rates_applied :
    let children : (Fin 2 → Table 2) := fun i =>
      if i = 0 then fun x _ => phase (x 0 = 1) else fun _ y => phase (y 0 = 1)
    ∃ c : ℝ, 0 < c ∧
      Weighted (gate children) (2 * (2 : ℝ) ^ (-c * 2 / logSize 2 ^ (4 * 1))) ∧
      Weighted (gate children)
        (2 * (2 : ℝ) ^ (-c * 2 / ((1 + 3) * logSize 2) ^ (4 * 1))) := by
  intro children
  obtain ⟨c, hc, hrates⟩ := WalshRank.Verified.rates 1 le_rfl
  obtain ⟨hunit, hpoly⟩ :=
    hrates 2 2 1 (gate children) (by decide) (by decide) le_rfl (computes_or_rect 2)
  exact ⟨c, hc,
    by simpa only [Nat.cast_ofNat] using hunit rfl,
    by simpa only [Nat.cast_ofNat, Nat.cast_one] using hpoly 1 (by decide) (by decide)⟩

/-- A rank-two predictor computes the one-bit Walsh table exactly. -/
theorem exact_correlation_applied :
    ∃ c : ℝ, 0 < c ∧
      |corr (walsh (n := 1))| ≤ 2 * (2 : ℝ) ^ (-c / logSize 2 ^ 2) := by
  obtain ⟨c, hc, h⟩ := Bridge.correlation
  refine ⟨c, hc, ?_⟩
  simpa only [Nat.cast_one, mul_one] using
    (h 1 2 walsh le_rfl (by decide) walsh_sign (Gates.Examples.exact_prank walsh (by norm_num))).1

/-- A negated equality leaf at the minimum fan-in and depth. -/
theorem negated_circuits_applied :
    ∃ c : ℝ, 0 < c ∧
      Weighted (-(fun x y : Word 1 => phase (x = y)))
        (2 * (2 : ℝ) ^ (-c / (logSize 1 ^ (4 * 1 - 2) * logSize 1 ^ 2))) := by
  obtain ⟨c, hc, h⟩ := Bridge.circuits 1 le_rfl
  refine ⟨c, hc, ?_⟩
  have leaf : Leaf 1 (fun x y : Word 1 => phase (x = y)) :=
    WalshRank.Verified.equality 1 (Word 1) id id
  simpa only [Nat.cast_one, mul_one] using
    h 1 1 1 _ le_rfl le_rfl le_rfl (Computes.neg (Computes.input leaf))

end WalshRank.Examples
