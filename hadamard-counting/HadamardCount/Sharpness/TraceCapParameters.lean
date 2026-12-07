/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
public import HadamardCount.Sharpness.GramCore
import HadamardCount.Sharpness.LogEstimates

/-!
# Parameters of Proposition 4.1(2)

The bound `L = ⌊√(E / n)⌋` on the entries of the integer box `[-L, L]^n` in the proof of
Proposition 4.1(2), the inequalities between it, the rank `s = ⌊n log log n / (4 log n)⌋`
and the bound `E = ⌊n² / s⌋` on the squared norm of a row that hold for every large `n`
(`TraceCapEstimates`), a lower bound `b` on the number of choices for each row of the
pigeonhole count (`trace_cap_lower_count_from_shell`), and the last step of the proof,
which turns the pigeonhole count into the lower bound `exp(n² (log log n)² / (80 log n))`
(`rate_from_integer_shell`).
-/

public section

namespace HadamardCount.Sharpness

open Filter Real
open scoped Topology BigOperators

/-- `E = ⌊n² / s⌋`, the bound on the squared norm of a row in the proof of
Proposition 4.1(2). -/
@[expose]
noncomputable def traceCapE (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ 2 / (traceCapS n : ℝ)⌋₊

/-- `L = ⌊√(E / n)⌋`, the bound on the entries of the integer box `[-L, L]^n` in the proof of
Proposition 4.1(2). -/
@[expose]
noncomputable def traceCapL (n : ℕ) : ℕ :=
  ⌊Real.sqrt ((traceCapE n : ℝ) / (n : ℝ))⌋₊

private theorem tendsto_natLogLog_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natLog_atTop

private theorem eventually_natLogLog_ge (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ≤ Real.log (Real.log (n : ℝ)) :=
  tendsto_natLogLog_atTop.eventually (eventually_ge_atTop x)

/-- The inequalities between `n`, `s`, `E` and `L` that the proof of Proposition 4.1(2)
uses. They hold for every large `n` (`eventually_traceCapEstimates`). -/
structure TraceCapEstimates (n : ℕ) : Prop where
  rows_pos : 0 < traceCapS n
  rows_lt : traceCapS n < n
  rows_lower : (n : ℝ) * Real.log (Real.log (n : ℝ)) / (5 * Real.log (n : ℝ)) ≤ traceCapS n
  rows_upper : (traceCapS n : ℝ) * (4 * Real.log (n : ℝ)) ≤
    (n : ℝ) * Real.log (Real.log (n : ℝ))
  logn_pos : 0 < Real.log (n : ℝ)
  loglogn_pos : 0 < Real.log (Real.log (n : ℝ))
  lower_box : Real.log (Real.log (n : ℝ)) / 3 ≤ Real.log (2 * (traceCapL n : ℝ) + 1)
  upper_box : Real.log (2 * (traceCapL n : ℝ) + 1) ≤ (2/3) * Real.log (Real.log (n : ℝ))
  log_gram : Real.log (2 * (traceCapE n : ℝ) + 1) ≤ (3/2) * Real.log (n : ℝ)
  room : 3 * Real.log (n : ℝ) + Real.log 2 ≤
    (n : ℝ) * Real.log (Real.log (n : ℝ)) / 24
  box_normSq : n * (traceCapL n)^2 ≤ traceCapE n
  trace_normSq : traceCapS n * traceCapE n ≤ n^2

theorem eventually_traceCapEstimates : ∀ᶠ n : ℕ in atTop, TraceCapEstimates n := by
  have hsmall := (Real.isLittleO_log_id_atTop.def (by norm_num : (0 : ℝ) < 1/3))
  filter_upwards [eventually_ge_atTop (100 : ℕ),
    eventually_natLog_ge 1, eventually_natLogLog_ge 1,
    eventually_natLogLog_ge (6 * Real.log 3 + 3 * Real.log 5),
    eventually_natLogSq_small (1/3600) (by norm_num),
    tendsto_natLogLog_atTop.eventually hsmall] with n hn hL1 hu1 huLog hsq hlogu
  let N : ℝ := n
  let l := Real.log N
  let u := Real.log l
  let r := traceCapS n
  let E := traceCapE n
  let L := traceCapL n
  let B := 2 * (L : ℝ) + 1
  change l ^ 2 ≤ (1/3600) * N at hsq
  change 1 ≤ l at hL1
  change 1 ≤ u at hu1
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < n)
  have hn100 : (100 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hl : 0 < l := by linarith
  have hu : 0 < u := by linarith
  have hul : u ≤ l := by
    have h := Real.log_le_sub_one_of_pos hl
    linarith
  have hlogu' : Real.log u ≤ u/3 := by
    change ‖Real.log u‖ ≤ (1/3) * ‖u‖ at hlogu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.le] at hlogu
    have hlogu'' := (le_abs_self (Real.log u)).trans hlogu
    linarith
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogn : 3600 * l ≤ N := by
    have h := mul_le_mul_of_nonneg_left hL1 hl.le
    nlinarith only [h, hsq]
  have hroom : 3 * l + Real.log 2 ≤ N * u / 24 := by
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith only [hlogn, hlog2, hn100, mul_le_mul_of_nonneg_left hu1 hN.le]
  have hrowMain : 20 ≤ N * u / l := by
    apply (le_div_iff₀ hl).mpr
    nlinarith only [hlogn, hl.le, mul_le_mul_of_nonneg_left hu1 hN.le]
  have hr0 : r = ⌊N * u / (4*l)⌋₊ := rfl
  have hrU : (r : ℝ) * (4*l) ≤ N*u := by
    apply (le_div_iff₀ (show 0 < 4*l by positivity)).mp
    rw [hr0]
    exact Nat.floor_le (by positivity)
  have hrL : N*u/(5*l) ≤ (r : ℝ) := by
    have h1 := Nat.lt_floor_add_one (N*u/(4*l))
    rw [← hr0] at h1
    have h2 := (div_lt_iff₀ (show 0 < 4*l by positivity)).mp h1
    have h3 := (le_div_iff₀ hl).mp hrowMain
    apply (div_le_iff₀ (show 0 < 5*l by positivity)).mpr
    nlinarith only [h2, h3]
  have hrP : (0 : ℝ) < r := (by positivity : 0 < N*u/(5*l)).trans_le hrL
  have hrN : (r : ℝ) ≤ N / 4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have h1 := mul_le_mul_of_nonneg_left hul hN.le
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hrU, h1]
  have hrlt : r < n := by
    have h' : (r : ℝ) < (n : ℝ) := hrN.trans_lt (by change N/4<N; linarith)
    exact_mod_cast h'
  have hE0 : E = ⌊N^2 / (r : ℝ)⌋₊ := rfl
  have hEfloor : (E : ℝ) ≤ N^2/(r : ℝ) := by rw [hE0]; exact Nat.floor_le (by positivity)
  have hTrace : r * E ≤ n^2 := by
    have h := (le_div_iff₀ hrP).mp hEfloor
    change (E : ℝ) * (r : ℝ) ≤ (n : ℝ)^2 at h
    rw [mul_comm] at h
    exact_mod_cast h
  have hEup : (E : ℝ) ≤ 5 * N * l / u := by
    apply hEfloor.trans
    rw [div_le_div_iff₀ hrP hu]
    have hh := (div_le_iff₀ (show 0 < 5*l by positivity)).mp hrL
    nlinarith only [mul_le_mul_of_nonneg_left hh hN.le]
  have hElow : 3*l/u ≤ (E : ℝ)/N := by
    have hfloor := Nat.lt_floor_add_one (N^2/(r : ℝ))
    rw [← hE0] at hfloor
    have h1 : 4 * N * l / u ≤ N^2 / (r : ℝ) := by
      rw [div_le_div_iff₀ hu hrP]
      nlinarith only [mul_le_mul_of_nonneg_left hrU hN.le]
    have hNu : u ≤ N*l := by
      refine hul.trans ?_
      have hN1 : (1 : ℝ) ≤ N := by linarith
      simpa using mul_le_mul_of_nonneg_right hN1 hl.le
    have h2 : 3*l/u*N ≤ (4*N*l/u) - 1 := by
      apply (mul_le_mul_iff_left₀ hu).mp
      have ha : (3*l/u*N)*u = 3*l*N := by field_simp [hu.ne']
      have hb : (4*N*l/u - 1)*u = 4*N*l - u := by field_simp [hu.ne']
      rw [ha, hb]
      nlinarith only [hNu]
    apply (le_div_iff₀ hN).mpr
    linarith only [h2, h1.trans_lt hfloor]
  have hEup' : (E : ℝ)/N ≤ 5*l/u := by
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ 5*N*l/u := hEup
      _ = _ := by ring
  let s := Real.sqrt ((E : ℝ) / N)
  have hs0 : s^2 = (E : ℝ)/N := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    have h' : 1 ≤ 3*l/u := by
      apply (le_div_iff₀ hu).mpr
      linarith
    by_contra! hf
    have h2 : s^2 < (1 : ℝ)^2 :=
      pow_lt_pow_left₀ hf (Real.sqrt_nonneg _) (by decide)
    rw [hs0] at h2
    norm_num at h2
    linarith [h'.trans hElow]
  have hsP : 0 < s := by linarith
  have hL0 : L = ⌊s⌋₊ := rfl
  have hLfloor : (L : ℝ) ≤ s := by rw [hL0]; exact Nat.floor_le (by positivity)
  have hBox : n * L^2 ≤ E := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hLfloor 2
    rw [hs0] at h
    have hh := (le_div_iff₀ hN).mp h
    change (L : ℝ)^2 * (n : ℝ) ≤ (E : ℝ) at hh
    rw [mul_comm] at hh
    exact_mod_cast hh
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hsB : s ≤ B := by
    have h := Nat.lt_floor_add_one s
    rw [← hL0] at h
    dsimp [B]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hB3 : B ≤ 3*s := by dsimp [B]; linarith
  have hlogs : Real.log s = (1/2) * Real.log ((E : ℝ) / N) := by
    have he := Real.log_pow s 2
    rw [hs0] at he
    norm_num at he
    linarith
  have hbLogL : u / 3 ≤ Real.log B := by
    have hLow := Real.log_le_log (show 0<3*l/u by positivity) hElow
    rw [Real.log_div (by positivity) hu.ne', Real.log_mul (by norm_num) hl.ne'] at hLow
    change Real.log 3 + u - Real.log u ≤ Real.log ((E : ℝ)/N) at hLow
    have hl3 := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
    have h := Real.log_le_log hsP hsB
    linarith only [hLow, hl3, h, hlogs, hlogu']
  have hbLogU : Real.log B ≤ (2/3)*u := by
    have hUp := Real.log_le_log (show (0:ℝ)<(E : ℝ)/N from (by positivity :
      0<3*l/u).trans_le hElow) hEup'
    rw [Real.log_div (by positivity) hu.ne', Real.log_mul (by norm_num) hl.ne'] at hUp
    change Real.log ((E : ℝ)/N) ≤ Real.log 5 + u - Real.log u at hUp
    have h := Real.log_le_log hBpos hB3
    rw [Real.log_mul (by norm_num) hsP.ne'] at h
    change 6 * Real.log 3 + 3 * Real.log 5 ≤ u at huLog
    linarith only [hUp, h, huLog, hlogs, hlogu0]
  have hsqrtN : 60*l ≤ Real.sqrt N := by
    have hh : (60*l)^2 ≤ (Real.sqrt N)^2 := by
      rw [Real.sq_sqrt hN.le]
      nlinarith only [hsq]
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hh
  have hEp : (E : ℝ) ≤ 5*N*l := by
    refine hEup.trans ?_
    apply (div_le_iff₀ hu).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 5*N*l by positivity)]
  have hGram' : 2*(E : ℝ)+1 ≤ N*Real.sqrt N := by
    have hh := mul_le_mul_of_nonneg_left hsqrtN hN.le
    have hNL : 1 ≤ N*l := by
      have h := mul_le_mul_of_nonneg_left hL1 hN.le
      nlinarith only [h, hn100]
    nlinarith only [hEp, hh, hNL]
  have hGram : Real.log (2*(E : ℝ)+1) ≤ (3/2)*l := by
    have h := Real.log_le_log (show 0<2*(E : ℝ)+1 by positivity) hGram'
    rw [Real.log_mul hN.ne' (Real.sqrt_pos.2 hN).ne', Real.log_sqrt hN.le] at h
    change Real.log (2*(E : ℝ)+1) ≤ l+l/2 at h
    linarith only [h]
  exact ⟨by exact_mod_cast hrP, hrlt, hrL, hrU, hl, hu, hbLogL, hbLogU,
    hGram, hroom, hBox, hTrace⟩

/-- Under `TraceCapEstimates n` there is `b ≥ 1` with
`(E + 1)(b + (2L + 1)^s) ≤ (2L + 1)^n` and `(1/4) n log log n ≤ log b`. -/
theorem trace_cap_lower_count_from_shell {n : ℕ} (h : TraceCapEstimates n) :
    ∃ b : ℕ, 1 ≤ b ∧
      (traceCapE n + 1) * (b + (2*traceCapL n+1)^(traceCapS n)) ≤ (2*traceCapL n+1)^n ∧
      (1/4 : ℝ) * n * Real.log (Real.log (n : ℝ)) ≤ Real.log (b : ℝ) := by
  let N : ℝ := n
  let l := Real.log N
  let u := Real.log l
  let r := traceCapS n
  let E := traceCapE n
  let B := 2 * (traceCapL n : ℝ) + 1
  let z := (7/24 : ℝ) * N * u
  let b := ⌊Real.exp z⌋₊
  have hB : 0 < B := by dsimp [B]; positivity
  have hZ := Real.exp_pos z
  have hu := h.loglogn_pos
  have hl := h.logn_pos
  have hr : (r : ℝ) ≤ N/4 := by
    have h' : u ≤ l := by linarith [Real.log_le_sub_one_of_pos hl]
    have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ N by positivity)
    have h''' := h.rows_upper
    change (r : ℝ) * (4*l) ≤ N*u at h'''
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith
  have hbU : (b : ℝ) ≤ Real.exp z := Nat.floor_le hZ.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hroom := h.room
  change 3*l+Real.log 2 ≤ N*u/24 at hroom
  have hz2 : Real.log 2 ≤ z := by dsimp [z]; linarith
  have h2Z : (2 : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr hz2
  have hbL : Real.exp z / 2 ≤ (b : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp z)
    change Real.exp z < (b : ℝ)+1 at hh
    linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hlogb : (1/4 : ℝ)*N*u ≤ Real.log (b : ℝ) := by
    have hp := Real.log_le_log (show 0 < Real.exp z /2 by positivity) hbL
    rw [Real.log_div hZ.ne' (by norm_num), Real.log_exp] at hp
    dsimp [z] at hp
    linarith
  have hX : B^r ≤ Real.exp z := by
    rw [← Real.exp_log (pow_pos hB _), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left h.upper_box (Nat.cast_nonneg (α := ℝ) r)
    change (r : ℝ) * Real.log B ≤ (r : ℝ) * ((2/3)*u) at hh
    dsimp [z]
    nlinarith [mul_le_mul_of_nonneg_right hr hu.le]
  have hLE : Real.log ((E : ℝ)+1) ≤ 3*l := by
    have hh := Real.log_le_log (show 0 < (E : ℝ)+1 by positivity)
      (show (E : ℝ)+1 ≤ 2*(E : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) E])
    have hGram : Real.log (2 * (E : ℝ)+1) ≤ (3/2)*l := h.log_gram
    linarith [hGram]
  have hTarget : (E : ℝ)+1 ≤ Real.exp (3*l) := by
    rw [← Real.exp_log (show 0 < (E : ℝ)+1 by positivity)]
    exact Real.exp_le_exp.mpr hLE
  have hHull : ((E : ℝ)+1) * ((b : ℝ)+B^r) ≤ B^n := by
    calc
      _ ≤ Real.exp (3*l) * (2*Real.exp z) := by
        gcongr
        linarith
      _ = Real.exp (3*l + Real.log 2 + z) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]; ring
      _ ≤ Real.exp (N*Real.log B) := by
        apply Real.exp_le_exp.mpr
        have hx := mul_le_mul_of_nonneg_left h.lower_box (show 0≤N by positivity)
        change N*(u/3) ≤ N*Real.log B at hx
        dsimp [z]
        linarith
      _ = B^n := by rw [Real.exp_nat_mul, Real.exp_log hB]
  refine ⟨b, by exact_mod_cast hb0, ?_, hlogb⟩
  dsimp [B] at hHull
  exact_mod_cast hHull

/-- The last step of the proof of Proposition 4.1(2): under `TraceCapEstimates n`, if
`b ≥ 1` has `(1/4) n log log n ≤ log b` and `b^s ≤ (2E + 1)^(s(s - 1)/2) · C` with `C > 0`,
then `exp(n² (log log n)² / (80 log n)) ≤ C`. -/
theorem rate_from_integer_shell {n b C : ℕ} (h : TraceCapEstimates n)
    (hb : 1≤b) (hC : 0<C)
    (hlogb : (1/4 : ℝ) * n * Real.log (Real.log (n : ℝ)) ≤ Real.log (b : ℝ))
    (hf : b ^ (traceCapS n) ≤
      (2 * traceCapE n + 1) ^ Fintype.card (OffDiagonal (traceCapS n)) * C) :
    Real.exp ((1/80 : ℝ) * (n : ℝ)^2 * (Real.log (Real.log (n : ℝ)))^2 /
      Real.log (n : ℝ)) ≤ (C : ℝ) := by
  let N : ℝ := n
  let l := Real.log N
  let u := Real.log l
  let r := traceCapS n
  let k := Fintype.card (OffDiagonal r)
  let D : ℝ := 2 * (traceCapE n : ℝ) + 1
  have hl := h.logn_pos
  have hu := h.loglogn_pos
  have hbP : (0 : ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have hCP : (0 : ℝ)<C := by exact_mod_cast hC
  have hD : 0<D := by dsimp [D]; positivity
  have hd : (b : ℝ)^r ≤ D^k * (C : ℝ) := by dsimp [D]; exact_mod_cast hf
  have hlb := Real.log_le_log (pow_pos hbP _) hd
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hD.ne') hCP.ne', Real.log_pow] at hlb
  have hk : 2 * (k : ℝ) ≤ (r : ℝ)^2 := by exact_mod_cast twice_card_offDiagonal_le r
  have hrU := h.rows_upper
  change (r : ℝ)*(4*l) ≤ N*u at hrU
  have hgram := h.log_gram
  change Real.log D ≤ (3/2)*l at hgram
  have hloss : (k : ℝ)*Real.log D ≤ (3/16)*(r : ℝ)*N*u := by
    have h1 := mul_le_mul_of_nonneg_left hgram (Nat.cast_nonneg (α := ℝ) k)
    have h2 := mul_le_mul_of_nonneg_right hk hl.le
    have h3 := mul_le_mul_of_nonneg_left hrU (Nat.cast_nonneg (α := ℝ) r)
    nlinarith
  have hgain : (1/16)*(r : ℝ)*N*u ≤ Real.log (C : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg (α := ℝ) r)
    nlinarith
  have hR := h.rows_lower
  change N*u/(5*l) ≤ (r : ℝ) at hR
  have hExp : (1/80)*N^2*u^2/l ≤ Real.log (C : ℝ) := by
    refine le_trans ?_ hgain
    have hp := (div_le_iff₀ (show 0<5*l by positivity)).mp hR
    have hpn := mul_le_mul_of_nonneg_right hp (show 0≤N*u by positivity)
    apply (div_le_iff₀ hl).mpr
    nlinarith
  rw [← Real.exp_log hCP]
  exact Real.exp_le_exp.mpr hExp

end HadamardCount.Sharpness
