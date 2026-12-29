module

public import BHP9GridPack
public import BHP9ClockBounds
public import BHT1HaarRanks
public import Mathlib.Data.Nat.Sqrt

import BHP9GridHaar

public section

/- Explicit width n = floor(sqrt r). No division at height zero. -/
noncomputable section
namespace BHP9.Packing
open Filter MeasureTheory
open Butson.TensorScale (traceValue normalizedRank trace_continuous rank_integral)
open Butson.SheetMeasure.Moments (ordinary)

theorem floor_scale (r : ℕ) (hr : 1 ≤ r) :
    Clock.scale r ≤ (2 : ℝ)^15 * (Nat.sqrt r : ℝ)^15 := by
  have hs : 0 < Nat.sqrt r := Nat.sqrt_pos.mpr hr
  have h1 : (1 : ℝ) ≤ (Nat.sqrt r : ℝ) := by exact_mod_cast (show 1 ≤ Nat.sqrt r from hs)
  have h2 : (r : ℝ) < ((Nat.sqrt r : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' r
  have sq : Real.sqrt (r : ℝ)^2 = r := Real.sq_sqrt (by positivity)
  have top : Real.sqrt (r : ℝ) ≤ 2 * Nat.sqrt r := by
    nlinarith only [sq, h2, h1, Real.sqrt_nonneg (r : ℝ),
      sq_nonneg ((Nat.sqrt r : ℝ)-1)]
  calc
    Clock.scale r = (Real.sqrt (r : ℝ)^2)^7 * Real.sqrt (r : ℝ) := by
      rw [sq]; rfl
    _ = Real.sqrt (r : ℝ)^15 := by ring
    _ ≤ (2 * (Nat.sqrt r : ℝ))^15 := pow_le_pow_left₀ (Real.sqrt_nonneg _) top _
    _ = _ := by rw [mul_pow]

variable {G J : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    [Fintype J] [DecidableEq J]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

include μ in
theorem ordinary_upper (A : G →* Matrix J J ℂ) (hc : ∀ i j, Continuous fun g => A g i j)
    (card : Fintype.card J = 36) {C D : ℝ} {d : G → G → ℝ}
    (bounds : Geometry (traceValue A) d C) (hd : 0 < D) (mesh : Mesh d D) :
    Clock.Upper (ordinary A) := by
  have pos := budget_pos bounds.pos hd
  refine ⟨2^15 * budget C D, by positivity, eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro r hr
  have h := haar_bound μ (trace_continuous A hc) bounds hd mesh
    (Nat.sqrt_pos.mpr hr) (Nat.sqrt_le' r)
  rw [rank_integral μ A hc r, Complex.norm_real, Real.norm_eq_abs] at h
  have read : normalizedRank A r = (ordinary A r : ℝ) / 36^r := by
    unfold normalizedRank
    rw [card]; norm_num
  rw [read, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ordinary A r : ℝ)/36^r),
      ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  calc
    _ ≤ (2^15 * (Nat.sqrt r : ℝ)^15) * (ordinary A r : ℝ) :=
      mul_le_mul_of_nonneg_right (floor_scale r hr) (by positivity)
    _ = 2^15 * ((Nat.sqrt r : ℝ)^15 * (ordinary A r : ℝ)) := by ring
    _ ≤ 2^15 * (budget C D * 36^r) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end BHP9.Packing
end
