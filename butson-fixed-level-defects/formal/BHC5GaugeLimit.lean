module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.GroupWithZero

public section

/-! Fixed-q ordinary powers. The natural dimension is cast before
subtraction, so the share is scaled by r^((g-c)/2) with real division. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

/-- Polynomial rescaling for a Gaussian contribution in dimension `d`. -/
@[expose] def weight (d r : ℕ) : ℝ := (r : ℝ) ^ ((d : ℝ) / 2)
/-- Square of the order of the inflated tensor power. -/
@[expose] def peak (q r : ℕ) : ℝ := (10 * (q : ℝ)) ^ (2 * r)
/-- Dimension of the row and column phase space of the inflated tensor power. -/
@[expose] def gauge (q r : ℕ) : ℝ := 2 * (10 * (q : ℝ)) ^ r - 1
/-- Sequence obtained by subtracting the row and column phase count at each height. -/
@[expose] def primed (q : ℕ) (F : ℕ → ℝ) (r : ℕ) := F r - gauge q r

/-- Limit of the defect per entry after the dimension-dependent rescaling. -/
@[expose] def Profile (q d : ℕ) (F : ℕ → ℝ) (A : ℝ) : Prop :=
  Tendsto (fun r => weight d r * (F r / peak q r)) atTop (𝓝 A)

/-- Limit of the rational share after rescaling by the half-difference of group dimensions. -/
@[expose] def Share (c g : ℕ) (X Y : ℕ → ℝ) (b : ℝ) : Prop :=
  Tendsto (fun r : ℕ => (r : ℝ) ^ (((g : ℝ) - (c : ℝ)) / 2) *
    (Y r / X r)) atTop (𝓝 b)

theorem weight_nonneg (d r : ℕ) : 0 ≤ weight d r :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem geom (d : ℕ) {x : ℝ} (hx : 0 ≤ x) (one : x < 1) :
    Tendsto (fun r => weight d r * x ^ r) atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℕ => (r : ℝ) ^ d * x ^ r) atTop (𝓝 0) := by
    simpa only [Nat.cast_pow] using tendsto_pow_const_mul_const_pow_of_lt_one d hx one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall fun r => mul_nonneg (weight_nonneg d r) (pow_nonneg hx r)) ?_
  apply (eventually_ge_atTop (1 : ℕ)).mono
  intro r hr
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx r)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
    (by linarith [show 0 ≤ (d : ℝ) from Nat.cast_nonneg _])

variable {q d c g : ℕ} {F X Y : ℕ → ℝ} {A B : ℝ}

theorem gauge_small (hq : 0 < q) (d : ℕ) : Profile q d (gauge q) 0 := by
  let b : ℝ := 10 * (q : ℝ)
  have hb : 1 < b := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq
    dsimp only [b]
    linarith
  have pos : 0 < b := lt_trans zero_lt_one hb
  have lo : 0 ≤ 1 / b := (div_pos zero_lt_one pos).le
  have hi : 1 / b < 1 := (div_lt_iff₀ pos).mpr (by rw [one_mul]; exact hb)
  have hi2 : (1 / b) ^ 2 < 1 := by
    calc
      (1 / b) ^ 2 = 1 / b * (1 / b) := pow_two _
      _ ≤ 1 * (1 / b) := mul_le_mul_of_nonneg_right hi.le lo
      _ = 1 / b := one_mul _
      _ < 1 := hi
  have lim := ((geom d lo hi).const_mul 2).sub (geom d (sq_nonneg _) hi2)
  rw [mul_zero, sub_zero] at lim
  unfold Profile
  apply lim.congr
  intro r
  change 2 * (weight d r * (1 / b) ^ r) - weight d r * ((1 / b) ^ 2) ^ r =
    weight d r * ((2 * b ^ r - 1) / b ^ (2 * r))
  have sw : ((1 / b) ^ 2) ^ r = ((1 / b) ^ r) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm 2 r, pow_mul]
  rw [sw, Nat.mul_comm 2 r, pow_mul, div_pow, one_pow]
  have nz : b ^ r ≠ 0 := pow_ne_zero _ (ne_of_gt pos)
  field_simp

theorem Profile.dephase (h : Profile q d F A) (hq : 0 < q) :
    Profile q d (primed q F) A := by
  have zero := gauge_small hq d
  unfold Profile at h zero ⊢
  have lim := h.sub zero
  rw [sub_zero] at lim
  apply lim.congr
  intro r
  change weight d r * (F r / peak q r) - weight d r * (gauge q r / peak q r) =
    weight d r * ((F r - gauge q r) / peak q r)
  rw [sub_div, mul_sub]

theorem Profile.eventual_pos (h : Profile q d F A) (ha : 0 < A) :
    ∀ᶠ r in atTop, 0 < F r := by
  unfold Profile at h
  apply ((tendsto_order.mp h).1 0 ha).mono
  intro r hr
  by_contra hf
  have hp : 0 ≤ peak q r := pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _
  exact (not_le.mpr hr) (mul_nonpos_of_nonneg_of_nonpos (weight_nonneg d r)
    (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hf) hp))

theorem Profile.share (hx : Profile q c X A) (hy : Profile q g Y B)
    (hq : 0 < q) (ha : 0 < A) : Share c g X Y (B / A) := by
  have xpos := hx.eventual_pos ha
  unfold Profile at hx hy
  unfold Share
  apply (hy.div hx (ne_of_gt ha)).congr'
  apply ((eventually_ge_atTop (1 : ℕ)).and xpos).mono
  intro r hr
  have pr : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr.1)
  have pq : 0 < (q : ℝ) := by exact_mod_cast hq
  have pn : peak q r ≠ 0 :=
    ne_of_gt (pow_pos (mul_pos (by norm_num) pq) _)
  have wn : weight c r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos pr _)
  have xn : X r ≠ 0 := ne_of_gt hr.2
  change (weight g r * (Y r / peak q r)) / (weight c r * (X r / peak q r)) =
    (r : ℝ) ^ (((g : ℝ) - (c : ℝ)) / 2) * (Y r / X r)
  rw [sub_div, Real.rpow_sub pr]
  change _ = (weight g r / weight c r) * (Y r / X r)
  field_simp

end Butson.SheetMeasure
end
