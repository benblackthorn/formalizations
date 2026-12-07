-- Modified for the Hadamard counting supplement. Remove measurability witnesses from the
-- `gammaMass_mono_set` call and the origin-membership and radius-nonnegativity arguments from
-- the `smul_add_ball_subset_smul` call. Delete the unused `closed_neighborhood_thickening` lemma.
-- Modified for the Hadamard counting supplement. The closedness lemma allows a zero scalar.
-- Redundant public imports removed for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.GaussianMeasure
public import Submission.Commons.Analysis.GaussianMeasure.gauss_cdf_tail_split
public import Submission.Commons.Analysis.GaussianMeasure.tail_shift_le
public import Submission.Commons.Analysis.GaussianMeasure.two_thirds_quantile_exists
public import Submission.Commons.Analysis.Convex.smul_add_ball_subset_smul
public import Submission.GaussIsoperimetricViaEhrhard

@[expose] public section

open Module Real MeasureTheory
open scoped Real BigOperators Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! # Gaussian concentration under dilation of a convex set

For a closed convex set `K` containing the closed ball of radius `r ≥ 0` centred at
zero, suppose `t > 0` and `γ_{1/t}(K) ≥ 2/3`. For `τ ≥ 0`, the mass
`γ_{1/(t+τ)}(K)` is at least `1 − exp(-π r² τ²)/3`.

The Gaussian isoperimetric inequality bounds the mass of a metric neighbourhood
of `t • K`. Convexity and the centered ball inclusion place the neighbourhood
of radius `r τ` inside `(t + τ) • K`. -/

namespace Submission.Concentration

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Let `U` be measurable with Gaussian mass at least `2/3` and let `ρ ≥ 0`.
The set of points within distance `ρ` of some point of `U` has Gaussian mass at
least `1 − exp(-πρ²)/3`. Apply the Gaussian isoperimetric inequality at the
`2/3` quantile and bound the shifted tail. -/
lemma concentration_neighborhood_two_thirds (U : Set E) (hU : MeasurableSet U)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hUγ : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass 1 U) :
    1 - Real.exp (-Real.pi * ρ ^ 2) / 3 ≤
      Submission.GaussianMeasure.gammaMass 1 {x : E | ∃ u ∈ U, dist x u ≤ ρ} := by
  rcases Commons.Analysis.GaussianMeasure.two_thirds_quantile_exists with ⟨σ₀, hσ₀pos, hσ₀⟩
  have hσ₀nonneg : 0 ≤ σ₀ := le_of_lt hσ₀pos
  have hUγ' : (∫ x : ℝ in {x : ℝ | x ≤ σ₀}, Real.exp (-Real.pi * x ^ 2)) ≤
      ∫ x in U, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    have heq : (∫ x : ℝ in {x : ℝ | x ≤ σ₀}, Real.exp (-Real.pi * x ^ 2)) =
        ∫ x in Set.Iio σ₀, Real.exp (-Real.pi * x ^ 2) := by
      exact MeasureTheory.integral_Iic_eq_integral_Iio (μ := (volume : Measure ℝ))
        (x := σ₀) (f := fun x => Real.exp (-Real.pi * x ^ 2))
    calc
      (∫ x : ℝ in {x : ℝ | x ≤ σ₀}, Real.exp (-Real.pi * x ^ 2))
          = ∫ x in Set.Iio σ₀, Real.exp (-Real.pi * x ^ 2) := heq
      _ = (2 : ℝ) / 3 := hσ₀
      _ ≤ ∫ x in U, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
        simpa [Submission.GaussianMeasure.gammaMass_one] using hUγ
  have hb := Commons.Analysis.GaussianMeasure.gaussian_isoperimetric_blowup U hU σ₀ ρ hρ hUγ'
  have htail_split (t : ℝ) : (∫ x : ℝ in Set.Iio t, Real.exp (-Real.pi * x ^ 2)) +
      (∫ x in Set.Ioi t, Real.exp (-Real.pi * x ^ 2)) = 1 :=
    Commons.Analysis.GaussianMeasure.gauss_cdf_tail_split t
  have htail₀ : (∫ x in Set.Ioi σ₀, Real.exp (-Real.pi * x ^ 2)) = 1 / 3 := by
    have hs := htail_split σ₀
    have hIio₀ : (∫ x in Set.Iio σ₀, Real.exp (-Real.pi * x ^ 2)) = (2 : ℝ) / 3 := hσ₀
    nlinarith
  have htail : (∫ x in Set.Ioi (σ₀ + ρ), Real.exp (-Real.pi * x ^ 2)) ≤
      Real.exp (-Real.pi * ρ ^ 2) / 3 := by
    have hts := Commons.Analysis.GaussianMeasure.tail_shift_le σ₀ ρ hσ₀nonneg hρ
    rw [htail₀] at hts
    simpa [div_eq_mul_inv] using hts
  have hLHS : 1 - Real.exp (-Real.pi * ρ ^ 2) / 3 ≤
      (∫ x : ℝ in {x : ℝ | x ≤ σ₀ + ρ}, Real.exp (-Real.pi * x ^ 2)) := by
    have heq2 : (∫ x : ℝ in {x : ℝ | x ≤ σ₀ + ρ}, Real.exp (-Real.pi * x ^ 2)) =
        ∫ x in Set.Iio (σ₀ + ρ), Real.exp (-Real.pi * x ^ 2) := by
      exact MeasureTheory.integral_Iic_eq_integral_Iio (μ := (volume : Measure ℝ))
        (x := σ₀ + ρ) (f := fun x => Real.exp (-Real.pi * x ^ 2))
    rw [heq2]
    have hsplit3 := htail_split (σ₀ + ρ)
    have hle : (∫ x in Set.Ioi (σ₀ + ρ), Real.exp (-Real.pi * x ^ 2)) ≤
        Real.exp (-Real.pi * ρ ^ 2) / 3 := htail
    nlinarith
  have hgoal : 1 - Real.exp (-Real.pi * ρ ^ 2) / 3 ≤
      ∫ x in {x : E | ∃ u ∈ U, dist x u ≤ ρ}, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    exact le_trans hLHS hb
  rwa [Submission.GaussianMeasure.gammaMass_one]

/-- A scalar multiple of a closed set is closed. -/
lemma smul_isClosed (c : ℝ) {K : Set E} (hK : IsClosed K) :
    IsClosed (c • K) := by
  have hf : IsClosedMap (fun x : E => c • x) := isClosedMap_smul₀ c
  have himg : IsClosed ((fun x : E => c • x) '' K) := hf K hK
  simpa using himg

/-- Let `K` be closed and convex and contain the closed ball of radius `r ≥ 0`
centred at zero. If `t > 0`, `τ ≥ 0`, and `γ_{1/t}(K) ≥ 2/3`, then
`γ_{1/(t+τ)}(K) ≥ 1 − exp(-π r² τ²)/3`. -/
lemma gamma_concentration (K : Set E) (hKcvx : Convex ℝ K) (hKcl : IsClosed K)
    (t τ r : ℝ) (ht : 0 < t) (hτ : 0 ≤ τ) (hr : 0 ≤ r)
    (hball : Metric.closedBall (0 : E) r ⊆ K)
    (hγ : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t) K) :
    1 - Real.exp (-Real.pi * (r * τ) ^ 2) / 3 ≤
      Submission.GaussianMeasure.gammaMass (1 / (t + τ)) K := by
  have htpos : 0 ≤ t := le_of_lt ht
  have htpτ : 0 < t + τ := by linarith
  have htne : t ≠ 0 := ne_of_gt ht
  have htpτne : t + τ ≠ 0 := ne_of_gt htpτ
  have hρnonneg : 0 ≤ r * τ := mul_nonneg hr hτ
  have hinc0 : t • K +ᵥ Metric.closedBall (0 : E) ((t + τ - t) * r) ⊆ (t + τ) • K := by
    exact Commons.Analysis.Convex.smul_add_ball_subset_smul (C := K) hKcvx htpos
      (by linarith) hball
  have hrad : (t + τ - t) * r = r * τ := by ring
  have hinc : t • K +ᵥ Metric.closedBall (0 : E) (r * τ) ⊆ (t + τ) • K := by
    rwa [hrad] at hinc0
  let N : Set E := {x : E | ∃ u ∈ t • K, dist x u ≤ r * τ}
  have hNKmeas : MeasurableSet (t • K) := (smul_isClosed t hKcl).measurableSet
  have hγ₁ : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass 1 (t • K) := by
    have h1 : Submission.GaussianMeasure.gammaMass 1 (t • K) =
        Submission.GaussianMeasure.gammaMass (1 / t) K := by
      rw [Submission.GaussianMeasure.gammaMass_one]
      rw [Submission.GaussianMeasure.gammaMass_inv_smul_set t htne K]
    rw [h1]
    exact hγ
  have hconc : 1 - Real.exp (-Real.pi * (r * τ) ^ 2) / 3 ≤
      Submission.GaussianMeasure.gammaMass 1 N := by
    dsimp [N]
    exact concentration_neighborhood_two_thirds (t • K) hNKmeas (r * τ) hρnonneg hγ₁
  have hNinc : N ⊆ (t + τ) • K := by
    intro x hx
    rcases hx with ⟨u, huK, hdist⟩
    have hballmem : x - u ∈ Metric.closedBall (0 : E) (r * τ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      simpa [dist_eq_norm] using hdist
    have hvadd : x ∈ t • K +ᵥ Metric.closedBall (0 : E) (r * τ) := by
      refine ⟨u, huK, x - u, hballmem, ?_⟩
      abel
    exact hinc hvadd
  calc
    1 - Real.exp (-Real.pi * (r * τ) ^ 2) / 3
        ≤ Submission.GaussianMeasure.gammaMass 1 N := hconc
    _ ≤ Submission.GaussianMeasure.gammaMass 1 ((t + τ) • K) := by
        exact Submission.GaussianMeasure.gammaMass_mono_set 1 hNinc
    _ = Submission.GaussianMeasure.gammaMass (1 / (t + τ)) K := by
        rw [Submission.GaussianMeasure.gammaMass_one]
        rw [Submission.GaussianMeasure.gammaMass_inv_smul_set (t + τ) htpτne K]

end Submission.Concentration
