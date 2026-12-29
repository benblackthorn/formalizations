module

public import BHC5GaugeLimit
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic

public section

/- Positive normalized moments to actual powers and logarithmic rates.
   No compact group or choice of measure is reconstructed here. -/
namespace BHT4Block.Tower

open Filter Asymptotics
open scoped Topology
open Butson.SheetMeasure

/-- Order of the ordinary tensor power as a real number. -/
@[expose] noncomputable def N (r : ℕ) : ℝ := (10 : ℝ)^r

theorem peak_one (r : ℕ) : peak 1 r = N r ^ 2 := by
  unfold peak N
  rw [Nat.cast_one,mul_one,Nat.mul_comm 2 r,pow_mul]

theorem peak_hundred (r : ℕ) : peak 1 r = (100 : ℝ) ^ r := by
  unfold peak
  rw [Nat.cast_one,mul_one,pow_mul]
  norm_num

theorem log_N (r : ℕ) : Real.log (N r) = (r : ℝ) * Real.log 10 :=
  Real.log_pow 10 r

/-- Dimension-dependent main term for a defect at order `10^r`. -/
@[expose] noncomputable def mainTerm (d : ℕ) (A : ℝ) (r : ℕ) : ℝ :=
  A * N r ^ 2 * (r : ℝ) ^ (-((d : ℝ) / 2))

variable {d g : ℕ} {X Y : ℕ → ℝ} {A B : ℝ}

theorem equivalent (h : Profile 1 d X A) (ha : 0 < A) :
    IsEquivalent atTop X (mainTerm d A) := by
  apply isEquivalent_of_tendsto_one
  unfold Profile at h
  have t := h.div_const A
  rw [div_self ha.ne'] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro r
  change weight d r * (X r / peak 1 r) / A = X r / mainTerm d A r
  rw [mainTerm, Real.rpow_neg (Nat.cast_nonneg r), peak_one, weight]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem weight_four (r : ℕ) : weight 4 r = (r : ℝ) ^ 2 := by
  unfold weight
  rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem share_control (k : 6 ≤ g) (ha : 0 < A) (hb : 0 < B)
    (x : Profile 1 4 X A) (y : Profile 1 g Y B) :
    ∀ᶠ r in atTop, 0 < X r ∧ 0 < Y r ∧
      (r : ℝ) * (Y r / X r) ≤ B/A + 1 ∧ Y r / X r ≤ 1/2 := by
  let M := B/A + 1
  have t := x.share y (by decide) ha
  unfold Share at t
  have up := t.eventually_le_const (show B/A < M by unfold M; linarith)
  have z := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const M
  have small := z.eventually_le_const (show 0 * M < (1:ℝ)/2 by norm_num)
  have kr : (1 : ℝ) ≤ ((g : ℝ) - ((4 : ℕ) : ℝ)) / 2 := by
    have kg : (6 : ℝ) ≤ g := by exact_mod_cast k
    norm_num; linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),x.eventual_pos ha,y.eventual_pos hb,
      up,small] with r hr hx hy h1 h2
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have e := Real.rpow_le_rpow_of_exponent_le hr' kr
  rw [Real.rpow_one] at e
  have w : (r : ℝ) * (Y r / X r) ≤ M :=
    (mul_le_mul_of_nonneg_right e (div_pos hy hx).le).trans h1
  refine ⟨hx,hy,w,?_⟩
  have rp : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr'
  calc
    Y r / X r ≤ M / (r : ℝ) := (le_div_iff₀ rp).2 (by rwa [mul_comm])
    _ = 1 / (r : ℝ) * M := by ring
    _ ≤ 1/2 := h2

theorem share_rate (k : 6 ≤ g) (ha : 0 < A) (hb : 0 < B)
    (x : Profile 1 4 X A) (y : Profile 1 g Y B) :
    IsBigO atTop (fun r => Y r / X r) (fun r => 1 / Real.log (N r)) := by
  refine isBigO_iff.2 ⟨(B/A + 1) * Real.log 10,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),share_control k ha hb x y] with r hr bounds
  obtain ⟨hx, hy, w, _⟩ := bounds
  have lp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have rp : 0 < (r : ℝ) := by exact_mod_cast (show (0:ℕ) < r from hr)
  have pos : 0 < Real.log (N r) := by rw [log_N]; exact mul_pos rp lp
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (div_pos hy hx),
    abs_of_pos (div_pos zero_lt_one pos), ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ pos).mpr
  rw [log_N, ← mul_assoc, mul_comm (_ / _) (r : ℝ)]
  exact mul_le_mul_of_nonneg_right w lp.le

theorem gap_rate (k : 6 ≤ g) (ha : 0 < A) (hb : 0 < B)
    (x : Profile 1 4 X A) (y : Profile 1 g Y B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop,
      c * (N r ^ 2 / Real.log (N r) ^ 3) ≤ X r - Y r := by
  have lp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨(A/4) * Real.log 10 ^ 3,by positivity,?_⟩
  have t := x
  unfold Profile at t
  have low := t.eventually_const_le (show A/2 < A by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℕ),share_control k ha hb x y,low]
    with r hr bounds hrX
  obtain ⟨hx, _, _, half⟩ := bounds
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r1
  have nz : 0 < N r ^ 2 := by unfold N; positivity
  have pos : 0 < Real.log (N r) := by rw [log_N]; exact mul_pos rp lp
  rw [weight_four, peak_one, ← mul_div_assoc] at hrX
  have floor := (le_div_iff₀ nz).mp hrX
  have small := (div_le_iff₀ hx).mp half
  have step : A/4 * N r ^ 2 ≤ (X r - Y r) * (r : ℝ)^2 := by
    have a := mul_le_mul_of_nonneg_right small (sq_nonneg (r : ℝ))
    linarith only [floor,a]
  have more : A/4 * N r ^ 2 ≤ (X r - Y r) * (r : ℝ)^3 := by
    calc
      _ ≤ A/4 * N r ^ 2 * (r : ℝ) := le_mul_of_one_le_right (by positivity) r1
      _ ≤ (X r - Y r) * (r : ℝ)^2 * (r : ℝ) :=
        mul_le_mul_of_nonneg_right step rp.le
      _ = _ := by ring
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos pos 3)).mpr
  rw [log_N, mul_pow]
  calc
    _ = (A/4 * N r ^ 2) * Real.log 10 ^ 3 := by ring
    _ ≤ ((X r - Y r) * (r : ℝ)^3) * Real.log 10 ^ 3 :=
      mul_le_mul_of_nonneg_right more (pow_pos lp 3).le
    _ = _ := by ring

end BHT4Block.Tower
