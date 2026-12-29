module

public import BHT1FamilyGauge
public import Mathlib.GroupTheory.Index

import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.SpecificLimits.Basic

public section

/- Gauge removal in the index theorem uses one fixed band. It takes
   no Gaussian law, finite determinant, or dimension hypothesis. -/
namespace Butson.TensorScale.Index

open Filter
open scoped Topology

variable {B : ℕ} {X Y : ℕ → ℝ} {k L : ℝ}

theorem band_dephase (hb : 2 < B) (hk : 0 < k)
    (low : ∀ r : ℕ, k * (1/2)^r ≤ X r / ((B : ℝ)^2)^r)
    (full : Tendsto (fun r => Y r / X r) atTop (𝓝 L)) :
    (∀ r, 0 < X r) ∧ (∀ᶠ r in atTop, 0 < cut B X r) ∧
    Tendsto (fun r => cut B Y r / cut B X r) atTop (𝓝 L) := by
  have b : (2 : ℝ) < B := by exact_mod_cast hb
  have b0 : 0 < (B : ℝ) := by linarith
  let p := (B : ℝ)^2 / 2
  have bp : (B : ℝ) < p := by unfold p; nlinarith
  have pp := b0.trans bp
  have expand (r : ℕ) : k * p^r ≤ X r := by
    have h := (le_div_iff₀ (by positivity : 0 < ((B : ℝ)^2)^r)).mp (low r)
    rw [mul_assoc,← mul_pow] at h
    simpa only [show (1/2 : ℝ)*(B : ℝ)^2 = p by unfold p; ring] using h
  have live (r : ℕ) := (mul_pos hk (pow_pos pp r)).trans_le (expand r)
  have ratio : Tendsto (fun r => gauge B r / X r) atTop (𝓝 0) := by
    have major : Tendsto (fun r : ℕ => (2/k) * ((B : ℝ)/p)^r) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg b0.le pp.le)
          ((div_lt_one pp).mpr bp)).const_mul (2/k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major ?_ ?_
    · refine Eventually.of_forall fun r => div_nonneg ?_ (live r).le
      unfold gauge
      linarith [one_le_pow₀ (n := r) (by linarith : (1 : ℝ) ≤ B)]
    refine Eventually.of_forall fun r => ?_
    calc
      _ ≤ 2*(B : ℝ)^r / X r :=
        div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (live r).le
      _ ≤ 2*(B : ℝ)^r / (k*p^r) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hk (pow_pos pp r)) (expand r)
      _ = _ := by rw [div_pow (B : ℝ) p,div_mul_div_comm]
  have keep : Tendsto (fun r => 1 - gauge B r / X r) atTop (𝓝 1) := by
    have t : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using t.sub ratio
  refine ⟨live,?_,?_⟩
  · filter_upwards [keep.eventually_const_lt zero_lt_one] with r hr
    exact sub_pos.mpr ((div_lt_one (live r)).mp (sub_pos.mp hr))
  have both := (full.sub ratio).div keep one_ne_zero
  rw [sub_zero,div_one] at both
  refine both.congr' (Eventually.of_forall fun r => ?_)
  change (Y r / X r - gauge B r / X r) / (1 - gauge B r / X r) =
    (Y r - gauge B r) / (X r - gauge B r)
  rw [show (1 : ℝ) = X r / X r from (div_self (live r).ne').symm,
    ← sub_div,← sub_div,div_div_div_cancel_right₀ (live r).ne']

variable {G : Type*} [Group G] (C : Subgroup G)

/-- Index limits and the equality criterion for a pair of defect sequences. -/
structure IndexLaw (B : ℕ) (X Y : ℕ → ℝ) : Prop where
  /-- The full real denominator is positive at every height. -/
  live : ∀ r, 0 < X r
  /-- The dephased denominator is positive from some height onward. -/
  anchored : ∀ᶠ r in atTop, 0 < cut B X r
  /-- The full ratio tends to inverse index, interpreted as zero at infinite index. -/
  full : Tendsto (fun r => Y r / X r) atTop (𝓝 ((C.index : ℝ)⁻¹))
  /-- Removing the gauge leaves the inverse-index limit unchanged. -/
  dephased : Tendsto (fun r => cut B Y r / cut B X r) atTop (𝓝 ((C.index : ℝ)⁻¹))
  /-- Equality at every positive height characterizes the whole group. -/
  identical : (∀ r : ℕ, 0 < r → X r = Y r) ↔ C = ⊤

theorem all_forces (full : Tendsto (fun r => Y r / X r) atTop (𝓝 ((C.index : ℝ)⁻¹)))
    (pos : ∀ᶠ r in atTop, 0 < X r) (h : ∀ r : ℕ, 0 < r → X r = Y r) : C = ⊤ := by
  have t : Tendsto (fun r => Y r / X r) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [pos,eventually_gt_atTop (0 : ℕ)] with r p hr
    rw [← h r hr,div_self p.ne']
  have one := tendsto_nhds_unique full t
  have exactOne : (C.index : ℝ) = 1 := by
    simpa only [inv_inv,inv_one] using congrArg (fun z : ℝ => z⁻¹) one
  exact Subgroup.index_eq_one.mp (by exact_mod_cast exactOne)

theorem anchored_identical (law : IndexLaw C B X Y) :
    (∀ r : ℕ, 0 < r → cut B X r = cut B Y r) ↔ C = ⊤ := by
  refine ⟨fun h => all_forces C law.dephased law.anchored h,?_⟩
  intro top r hr
  rw [cut,cut,law.identical.mpr top r hr]

end Butson.TensorScale.Index
