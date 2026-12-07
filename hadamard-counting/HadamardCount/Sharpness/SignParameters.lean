/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
public import HadamardCount.Sharpness.GramCore
import HadamardCount.Sharpness.LogEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Parameters of Proposition 4.1(1)

The inequalities between the dimensions `b = ⌈log₂ n⌉`, `m = n - b` and
`r = ⌊2m / log₂ m⌋` of Proposition 4.1(1) that hold for every large `n`
(`SignEstimates`), and the last step of the proof, which turns the pigeonhole count into
the lower bound `2^((log 2 / 48) n² / log n)` (`sign_rate_from_realizations`).
-/

public section

namespace HadamardCount.Sharpness

open Filter Real
open scoped Topology BigOperators

private theorem log_signIndices_le (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ singularB n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h : Real.log (n : ℝ) ≤ (singularB n : ℝ) * Real.log 2 := by
    have ht := Nat.le_ceil (Real.logb 2 (n : ℝ))
    change Real.logb 2 (n : ℝ) ≤ (singularB n : ℝ) at ht
    rw [Real.logb] at ht
    exact (div_le_iff₀ h2).mp ht
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log hnR, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  exact_mod_cast he

/-- The inequalities between `n`, `b`, `m` and `r` that the proof of Proposition 4.1(1)
uses. They hold for every large `n` (`eventually_signEstimates`). -/
structure SignEstimates (n : ℕ) : Prop where
  cols : singularB n + singularM n = n
  indices : n ≤ 2 ^ singularB n
  rows_pos : 0 < singularR n
  rows_lt : singularB n + singularR n < n
  cols_pos : 1 ≤ singularM n
  log_pos : 0 < Real.log (n : ℝ)
  mid_log_pos : 0 < Real.log (singularM n : ℝ)
  half_le_cols : (n : ℝ) / 2 ≤ (singularM n : ℝ)
  mid_log_le : Real.log (singularM n : ℝ) ≤ Real.log (n : ℝ)
  rows_lb : (singularM n : ℝ) * Real.log 2 / Real.log (singularM n : ℝ) ≤ singularR n
  rows_ub_mul : (singularR n : ℝ) * Real.log (singularM n : ℝ) ≤
    2 * (singularM n : ℝ) * Real.log 2
  rank_bound : ((singularB n + singularR n : ℕ) : ℝ) ≤
    (1 + 4 * Real.log 2) * (n : ℝ) / Real.log (n : ℝ)
  loss_slack : 6 * (2 + Real.log 6) ≤ Real.log (singularM n : ℝ)
  normalization_slack : 48 * Real.log (n : ℝ) ≤ Real.log 2 * (n : ℝ) ^ 2

theorem eventually_signEstimates : ∀ᶠ n : ℕ in atTop, SignEstimates n := by
  let a := Real.log 2
  let C := 1 + 4 * a
  let D := 1 / a + 1
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hε : 0 < min (1 / (2 * D)) (a / 4) := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (12 : ℕ),
    eventually_natLog_ge 1, eventually_natLog_ge (2 * a),
    eventually_natLog_ge (C+1), eventually_natLog_ge (12 * (2 + Real.log 6)),
    eventually_natLogSq_small _ hε] with n hn hL1 hL2 hLC hLK hsmall
  let N : ℝ := n
  let L := Real.log N
  let t := singularB n
  let m := singularM n
  let r := singularR n
  let M := Real.log (m : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < n)
  change 1 ≤ L at hL1
  have hL : 0 < L := by linarith
  have hs₁ : L ^ 2 ≤ N / (2 * D) := by
    calc
      _ ≤ min (1 / (2*D)) (a/4) * N := hsmall
      _ ≤ (1 / (2*D)) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le
      _ = _ := by ring
  have hs₂ : L ≤ a * N / 4 := by
    have : L ≤ L ^ 2 := by nlinarith
    refine this.trans (hsmall.trans ?_)
    calc
      _ ≤ (a/4)*N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le
      _ = _ := by ring
  have ht : (t : ℝ) ≤ D * L := by
    have hh : 0 ≤ Real.logb 2 N := by rw [Real.logb]; positivity
    have hc := (Nat.ceil_lt_add_one hh).le
    change (t : ℝ) ≤ Real.logb 2 N + 1 at hc
    rw [Real.logb] at hc
    dsimp [D]
    have he : (1 / a + 1) * L = L / a + L := by ring
    rw [he]
    exact hc.trans (by linarith)
  have htL : (t : ℝ) * L ≤ N / 2 := by
    apply (mul_le_mul_of_nonneg_right ht hL.le).trans
    have hd := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hs₁
    nlinarith
  have htN : (t : ℝ) ≤ N / 2 := by
    have h := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg (α := ℝ) t)
    nlinarith
  have htn : t ≤ n := by
    have h : (t : ℝ) ≤ (n : ℝ) := by change (t : ℝ) ≤ N; linarith
    exact_mod_cast h
  have hcols : t + m = n := by
    change t + (n - t) = n
    omega
  have hmHalf : N / 2 ≤ (m : ℝ) := by
    have h := congrArg (fun q : ℕ => (q : ℝ)) hcols
    push_cast at h
    linarith
  have hmN : m ≤ n := by omega
  have hmPos : (0 : ℝ) < m := by linarith
  have hmNat : 0 < m := by exact_mod_cast hmPos
  have hmLog : M ≤ L :=
    Real.log_le_log hmPos (by dsimp [N]; exact_mod_cast hmN)
  have hLm : L/2 ≤ M := by
    have hh := Real.log_le_log (show (0 : ℝ) < N/2 by positivity) hmHalf
    rw [Real.log_div hN.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hh
    change L - a ≤ M at hh
    change 2 * a ≤ L at hL2
    linarith
  have hM : 0 < M := by linarith
  have hratio : 1 ≤ (m : ℝ) * a / M := by
    apply (le_div_iff₀ hM).mpr
    rw [one_mul]
    calc
      M ≤ L := hmLog
      _ ≤ a * N / 4 := hs₂
      _ ≤ (m : ℝ) * a := by nlinarith
  have hrform : r = ⌊2 * (m : ℝ) * a / M⌋₊ := by
    have hq : 2 * (m : ℝ) / Real.logb 2 (m : ℝ) = 2 * (m : ℝ) * a / M := by
      rw [Real.logb, div_div_eq_mul_div]
    change ⌊2 * (m : ℝ) / Real.logb 2 (m : ℝ)⌋₊ = _
    rw [hq]
  have hrL : (m : ℝ) * a / M ≤ (r : ℝ) := by
    have hg := Nat.lt_floor_add_one (2 * (m : ℝ) * a / M)
    rw [← hrform] at hg
    have he : 2 * (m : ℝ) * a / M = 2 * ((m : ℝ) * a / M) := by ring
    rw [he] at hg
    linarith
  have hrU : (r : ℝ) ≤ 2 * (m : ℝ) * a / M := by
    rw [hrform]
    apply Nat.floor_le
    positivity
  have hrM := (le_div_iff₀ hM).mp hrU
  have hrPos : 0 < r := by
    have h : (0 : ℝ) < r := by linarith
    exact_mod_cast h
  have hrL' : (r : ℝ) * L ≤ 4 * a * N := by
    have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmN
    have hp := mul_le_mul_of_nonneg_left hLm (Nat.cast_nonneg (α := ℝ) r)
    nlinarith [mul_le_mul_of_nonneg_left hm' ha.le]
  have htr : ((t+r : ℕ) : ℝ) ≤ C * N / L := by
    rw [Nat.cast_add]
    apply (le_div_iff₀ hL).mpr
    dsimp [C]
    nlinarith
  have hrlt : t+r < n := by
    have h : C * N / L < N := by
      apply (div_lt_iff₀ hL).mpr
      change C+1 ≤ L at hLC
      nlinarith
    have htn' : ((t+r : ℕ) : ℝ) < (n : ℝ) := htr.trans_lt h
    exact_mod_cast htn'
  have hscale : 48 * L ≤ a * N^2 := by
    have hN12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change (12 : ℝ) ≤ N at hN12
    nlinarith
  refine ⟨hcols, log_signIndices_le n (by omega), hrPos, hrlt,
    (Nat.succ_le_iff).2 hmNat, hL, hM, hmHalf, hmLog, hrL, hrM, htr, ?_, hscale⟩
  change 12 * (2 + Real.log 6) ≤ L at hLK
  linarith

/-- The last step of the proof of Proposition 4.1(1): if `u = m^(1/3)` and a count `A ≥ 1`
satisfies `2^(rm) ≤ 2A (e² · 6u²)^(r(r - 1)/2)`, then `A ≥ 2^((log 2 / 48) n² / log n)`. -/
theorem sign_rate_from_realizations {n A : ℕ} (h : SignEstimates n) {u : ℝ}
    (hu : 0 < u) (hu3 : u^3 = singularM n) (hA : 0 < A)
    (hf :
      (2 : ℝ) ^ (singularR n * singularM n) ≤
        2 * (A : ℝ) * (Real.exp 2 * (6 * u ^ 2)) ^
          Fintype.card (OffDiagonal (singularR n))) :
    (2 : ℝ) ^ ((Real.log 2 / 48) * (n : ℝ)^2 / Real.log (n : ℝ)) ≤ (A : ℝ) := by
  let a := Real.log 2
  let m := singularM n
  let r := singularR n
  let N : ℝ := n
  let L := Real.log N
  let M := Real.log (m : ℝ)
  let k := Fintype.card (OffDiagonal r)
  let Z := Real.exp 2 * (6 * u^2)
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hZ : 0 < Z := by positivity
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hlogu : M = 3 * Real.log u := by
    rw [show M = Real.log (m : ℝ) from rfl, ← hu3, Real.log_pow]
    norm_num
  have hZlog : Real.log Z = 2 + Real.log 6 + (2/3) * M := by
    dsimp [Z]
    rw [Real.log_mul (Real.exp_ne_zero 2) (by positivity), Real.log_exp,
      Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by positivity), Real.log_pow]
    norm_num
    linarith
  have hZupper : Real.log Z ≤ (5/6) * M := by
    rw [hZlog]
    linarith [h.loss_slack]
  have hk : 2 * (k : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast twice_card_offDiagonal_le r
  have hM : 0 < M := h.mid_log_pos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcharge : (k : ℝ) * Real.log Z ≤ (5/6) * ((r : ℝ) * m * a) := by
    have hh1 := mul_le_mul_of_nonneg_left hZupper (Nat.cast_nonneg (α := ℝ) k)
    have hh2 := mul_le_mul_of_nonneg_right hk hM.le
    have hh3 := mul_le_mul_of_nonneg_left h.rows_ub_mul hr0
    nlinarith
  change (2 : ℝ) ^ (r*m) ≤ 2 * (A : ℝ) * Z ^ k at hf
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2^(r*m)) hf
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hAR.ne', Real.log_pow] at hlog
  change ((r*m : ℕ) : ℝ) * a ≤ a + Real.log A + (k : ℝ) * Real.log Z at hlog
  push_cast at hlog
  have hL : 0 < L := h.log_pos
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN : 0 ≤ N := Nat.cast_nonneg n
  have hrml : (a * N^2 / 4) / L ≤ (r : ℝ) * m := by
    have hl := (div_le_iff₀ hM).mp h.rows_lb
    have h1 := mul_le_mul_of_nonneg_right hl hm
    have h2 := mul_le_mul_of_nonneg_left h.mid_log_le
      (show 0 ≤ (r : ℝ) * m by positivity)
    have h3 : (N/2)^2 ≤ (m : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) h.half_le_cols 2
    have h4 := mul_le_mul_of_nonneg_right h3 ha.le
    apply (div_le_iff₀ hL).mpr
    nlinarith
  have hnorm : a ≤ (a^2/48) * N^2 / L := by
    apply (le_div_iff₀ hL).mpr
    have hh := mul_le_mul_of_nonneg_right h.normalization_slack ha.le
    nlinarith
  have hfinal : (a^2 / 48) * N^2 / L ≤ Real.log A := by
    have hscale : 12 * ((a^2 / 48) * N^2 / L) ≤ (r : ℝ) * m * a := by
      calc
        _ = (a * N^2 / 4 / L) * a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrml ha.le
    nlinarith only [hscale, hnorm, hlog, hcharge]
  have hrpow : (2 : ℝ) ^ ((a/48) * N^2 / L) =
      Real.exp ((a^2/48) * N^2 / L) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [a]
    ring
  rw [show ((2 : ℝ) ^ ((Real.log 2 / 48) * (n : ℝ)^2 / Real.log (n : ℝ))) =
      (2 : ℝ) ^ ((a/48) * N^2 / L) from rfl, hrpow, ← Real.exp_log hAR]
  exact Real.exp_le_exp.mpr hfinal

end HadamardCount.Sharpness
