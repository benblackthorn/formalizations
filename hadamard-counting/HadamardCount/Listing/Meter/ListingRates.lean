/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.ListingBasic
public import HadamardCount.Counting.SingleScale.SingleScaleRates

/-!
# The rates of the time bounds

`perRowRate n` is `n^2 / log(3+n)`, the rate of the time bounds under the per-row cap and
for signs and ternary entries. Under the trace bound the rate is
`Counting.singleScaleTraceCapRate n`, which is `n^2 (log log(3+n))^2 / log(3+n)`, the rate
of Theorem 3.3. Both rates are defined at `n = 0`, where they vanish.
`multiscaleRate_le_perRowRate` bounds the rate `n^2 / log(3n)` of Theorem 3.1 by twice
`perRowRate n` for `n ≥ 1`. `row_scans_perRow` bounds the number `(2E+1)^n` of radix codes
of a row by `exp (C * perRowRate n)` when `E ≤ K^2 n^2`, and `perRowRate_le_traceCapRate`
compares the two rates.
-/

public section

namespace HadamardCount.Listing

/-- The rate `n^2 / log(3+n)` under the per-row cap and for signs and ternary entries. -/
@[expose] noncomputable def perRowRate (n : ℕ) : ℝ := (n:ℝ)^2 / Real.log (3+(n:ℝ))

theorem perRowRate_nonneg (n : ℕ) : 0 ≤ perRowRate n :=
  div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

theorem traceCapRate_nonneg (n : ℕ) : 0 ≤ Counting.singleScaleTraceCapRate n :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

/-- The rate `n^2 / log(3n)` of Theorem 3.1 is at most twice `perRowRate n` for `n ≥ 1`,
since `3 + n ≤ (3n)^2`. -/
theorem multiscaleRate_le_perRowRate {C : ℝ} (hC : 0≤C) {n : ℕ} (hn : 1≤n) :
    C*(n:ℝ)^2/Real.log (3*(n:ℝ)) ≤ 2*C*perRowRate n := by
  let x : ℝ := n
  have hx : 1≤x := by dsimp [x]; exact_mod_cast hn
  have h3 : 0<Real.log (3*x) := Real.log_pos (by linarith)
  have h4 : 0<Real.log (3+x) := Real.log_pos (by linarith)
  have hden : Real.log (3+x) ≤ 2*Real.log (3*x) := by
    rw [show (2:ℝ)*Real.log (3*x) = Real.log ((3*x)^2) by simp]
    apply Real.log_le_log (by linarith)
    nlinarith [sq_nonneg (x-1)]
  change C*x^2/Real.log (3*x) ≤ 2*C*(x^2/Real.log (3+x))
  calc
    C*x^2/Real.log (3*x) ≤ 2*C*x^2/Real.log (3+x) := by
      apply (div_le_div_iff₀ h3 h4).mpr
      nlinarith [mul_le_mul_of_nonneg_left hden (mul_nonneg hC (sq_nonneg x))]
    _ = 2*C*(x^2/Real.log (3+x)) := by ring

private theorem log_le_root {x : ℝ} (hx : 0<x) : Real.log x ≤ 2*Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h; linarith

/-- For `K ≥ 1`, `n ≥ 1` and `E ≤ K^2 n^2`, a row has at most
`exp (C * perRowRate n)` radix codes, with `C > 0` depending only on `K`. -/
theorem row_scans_perRow (K : ℝ) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ (n E : ℕ), 1≤n → (E:ℝ)≤K^2*(n:ℝ)^2 →
      (((radix E)^n:ℕ):ℝ) ≤ Real.exp (C*perRowRate n) := by
  let c : ℝ := 2*K^2+1
  let C : ℝ := (Real.log c+4)*(Real.log 4+2)
  have hc : 1≤c := by dsimp [c]; nlinarith [sq_nonneg K]
  have hlc := Real.log_nonneg hc
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n E hn hE
  let x : ℝ := n
  have hx : 1≤x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hrt : 1≤Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hrt2 := Real.sq_sqrt hx0.le
  have hb : (radix E:ℝ)≤c*x^2 := by
    dsimp [c,x] at *
    unfold radix; push_cast; nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hb0 : 0 < (radix E : ℝ) := by unfold radix; positivity
  have hlgb := Real.log_le_log hb0 hb
  rw [Real.log_mul (by positivity : c≠0) (by positivity : x^2≠0), Real.log_pow] at hlgb
  norm_num only [Nat.cast_ofNat] at hlgb
  have lb : Real.log (radix E : ℝ) ≤ (Real.log c+4)*Real.sqrt x := by
    have := log_le_root hx0
    nlinarith [mul_le_mul_of_nonneg_left hrt hlc]
  have ld : Real.log (3+x) ≤ (Real.log 4+2)*Real.sqrt x := by
    have h4 : Real.log (3+x) ≤ Real.log (4*x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h4
    have := log_le_root hx0
    nlinarith [mul_le_mul_of_nonneg_left hrt hl4]
  have ld0 : 0 < Real.log (3+x) := Real.log_pos (by linarith)
  have prod := mul_le_mul lb ld ld0.le (by positivity : 0≤(Real.log c+4)*Real.sqrt x)
  have hp : Real.log (radix E : ℝ)*Real.log (3+x) ≤ C*x := by
    calc _ ≤ _ := prod
         _ = C*(Real.sqrt x)^2 := by dsimp [C]; ring
         _ = _ := by rw [hrt2]
  have hbr : x*Real.log (radix E : ℝ) ≤ C*perRowRate n := by
    change x*_ ≤ C*(x^2/Real.log (3+x))
    rw [←mul_div_assoc]
    apply (le_div_iff₀ ld0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp hx0.le]
  calc
    (((radix E)^n : ℕ) : ℝ) = Real.exp (x*Real.log (radix E:ℝ)) := by
      push_cast; rw [←Real.log_pow,Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr hbr

/-- `perRowRate n` is at most a constant times the trace-bound rate
`Counting.singleScaleTraceCapRate n`, for every `n`. -/
theorem perRowRate_le_traceCapRate : ∃ A : ℝ, 0<A ∧ ∀ n : ℕ,
    perRowRate n≤A*Counting.singleScaleTraceCapRate n := by
  let e := Real.log (Real.log (3+(0:ℝ)))
  have he : 0<e := by simpa [e] using Counting.loglog_positive 0
  refine ⟨1/e^2,by positivity,?_⟩
  intro n
  let x : ℝ := n
  have hx : 0≤x := Nat.cast_nonneg n
  have h4 : 0<Real.log (3+x) := Real.log_pos (by linarith)
  have hnum : e^2 ≤ (Real.log (Real.log (3+x)))^2 := by
    apply pow_le_pow_left₀ he.le
    apply Real.log_le_log
    · apply Real.log_pos; norm_num
    · apply Real.log_le_log <;> linarith
  change x^2/Real.log (3+x) ≤ (1/e^2)*(x^2*(Real.log (Real.log (3+x)))^2/Real.log (3+x))
  calc
    x^2/Real.log (3+x) = (1/e^2)*(x^2*e^2/Real.log (3+x)) := by field_simp
    _ ≤ _ := by gcongr

end HadamardCount.Listing
