/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.GoodExtension
import HadamardCount.PartialHadamard.Good
import HadamardCount.PartialHadamard.Survival.VoronoiPhase
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The Voronoi cell `𝓕_k` and the three regions

The closed Voronoi cell `𝓕_k` of the period lattice `(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`
has `|θ_a| ≤ π/2` and contains the unit ball, since every nonzero lattice point has norm
at least `π/√2`. The ball of radius `300 √(k/n)` and the major region are measurable, so
when `300² k / n ≤ 1` the integral over `𝓕_k` is the sum of the integrals over the major
region, the inner region and the outer region (`voronoiCell_integral_split`).
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory

theorem voronoiCell_isClosed (k : ℕ) : IsClosed (voronoiCell k) := by
  classical
  rw [show voronoiCell k =
    ⋂ m : {m : Fin k → ℤ // Even (∑ i, m i)},
      {θ : Fin k → ℝ | squaredNorm θ ≤
        squaredNorm (fun i => θ i - (Real.pi / 2) * ((m.val i : ℤ) : ℝ))} by
    ext θ
    simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]]
  refine isClosed_iInter (fun m => isClosed_le ?_ ?_)
  · change Continuous (fun θ : Fin k → ℝ => ∑ i, (θ i)^2)
    fun_prop
  · change Continuous (fun θ : Fin k → ℝ => ∑ i, (θ i - (Real.pi/2) * (m.val i : ℝ))^2)
    fun_prop

/-- A nonzero `m ∈ ℤ^k` with even coordinate sum has `‖m‖² ≥ 2`. -/
theorem even_lattice_normSq_ge_two {k : ℕ} (m : Fin k → ℤ)
    (hmEven : Even (∑ i, m i)) (hm : m ≠ 0) :
    (2 : ℤ) ≤ ∑ i, (m i)^2 := by
  classical
  have hps (i : Fin k) : ∃ q : ℤ, (m i)^2 = m i + 2*q := by
    obtain ⟨d, hd | hd⟩ := Int.even_or_odd' (m i)
    · refine ⟨d*(2*d-1), ?_⟩
      rw [hd]
      ring
    · refine ⟨d*(2*d+1), ?_⟩
      rw [hd]
      ring
  choose q hq using hps
  have he : Even (∑ i, (m i)^2) := by
    obtain ⟨a, ha⟩ := hmEven
    refine ⟨a + ∑ i, q i, ?_⟩
    simp_rw [hq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha]
    ring
  have hex : ∃ i, m i ≠ 0 := by
    by_contra! hh
    exact hm (funext hh)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ j, (m j)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
      (fun j _ => sq_nonneg (m j)) (Finset.mem_univ i))
  obtain ⟨d, hd⟩ := he
  omega

/-- The closed unit ball lies in `𝓕_k`. -/
theorem voronoiCell_contains_unit {k : ℕ} (θ : Fin k → ℝ)
    (hθ : squaredNorm θ ≤ 1) : θ ∈ voronoiCell k := by
  classical
  intro m hEven
  by_cases hm : m = 0
  · subst m
    simp [squaredNorm]
  let u (i : Fin k) : ℝ := (Real.pi / 2) * (m i : ℝ)
  have hmin : 2 ≤ ∑ i : Fin k, ((m i : ℤ) : ℝ)^2 := by
    exact_mod_cast even_lattice_normSq_ge_two m hEven hm
  have hscl : squaredNorm u =
      (Real.pi / 2)^2 * ∑ i : Fin k, ((m i : ℤ) : ℝ)^2 := by
    simp only [squaredNorm, u, mul_pow, Finset.mul_sum]
  have hU : 4 ≤ squaredNorm u := by
    rw [hscl]
    have hh := mul_le_mul_of_nonneg_left hmin (sq_nonneg (Real.pi / 2))
    have hπ := Real.pi_gt_three
    nlinarith
  have hcs : (∑ i, θ i * u i)^2 ≤ squaredNorm θ * squaredNorm u :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θ u
  have hProd := mul_le_mul_of_nonneg_right hθ (squaredNorm_nonneg u)
  have hdot : 2 * (∑ i, θ i * u i) ≤ squaredNorm u := by
    by_contra! habs
    have hs : 0 ≤ squaredNorm u / 2 := by linarith
    have h_ineq : squaredNorm u / 2 < ∑ i, θ i * u i := by linarith
    have hh := (sq_lt_sq₀ hs (hs.trans h_ineq.le)).2 h_ineq
    have hsq := mul_nonneg (show 0 ≤ squaredNorm u - 4 by linarith)
      (squaredNorm_nonneg u)
    nlinarith
  have hnorm :
      squaredNorm (fun i => θ i - u i) =
        squaredNorm θ - 2 * (∑ i, θ i * u i) + squaredNorm u := by
    simp only [squaredNorm, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change squaredNorm θ ≤ squaredNorm (fun i => θ i - u i)
  rw [hnorm]
  linarith

theorem rkBall_subset_voronoi (k n : ℕ)
    (hR : (300 * Real.sqrt ((k : ℝ) / (n : ℝ)))^2 ≤ 1) :
    rkBall k n ⊆ voronoiCell k := by
  intro θ hθ
  exact voronoiCell_contains_unit θ ((show _ < _ from hθ).le.trans hR)

theorem rkBall_measurable (k n : ℕ) : MeasurableSet (rkBall k n) := by
  apply IsOpen.measurableSet
  exact isOpen_lt (show Continuous (fun θ : Fin k → ℝ => ∑ i, (θ i)^2) by fun_prop)
    continuous_const

theorem majorRegion_measurable {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) :
    MeasurableSet (majorRegion A) := by
  have heq : majorRegion A = rkBall k n ∩
      ⋂ j : Fin n, {θ : Fin k → ℝ | |columnPhase A θ j| < Real.pi / 4} := by
    ext θ
    simp [majorRegion]
  rw [heq]
  exact (rkBall_measurable k n).inter (MeasurableSet.iInter fun j =>
    (isOpen_lt (by dsimp [columnPhase]; fun_prop) continuous_const).measurableSet)

private theorem integrable_voronoi {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) :
    IntegrableOn (fun θ => (tiltIntegrand A v θ).re) (voronoiCell k) := by
  let B : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ =>
    Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : voronoiCell k ⊆ B := by
    intro θ hθ i hi
    exact abs_le.mp (voronoiCell_coordinate_bound hθ i)
  have hc : Continuous (fun θ => (tiltIntegrand A v θ).re) := by
    dsimp only [tiltIntegrand, columnPhase]
    fun_prop
  exact (hc.continuousOn.integrableOn_compact hB).mono_set hsub

/-- When `300² k / n ≤ 1`, the integral over `𝓕_k` is the sum of the integrals over the major
region, the inner region and the outer region; the three sets partition `𝓕_k` exactly. -/
theorem voronoiCell_integral_split {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) (hR : (300 * Real.sqrt ((k : ℝ) / (n : ℝ)))^2 ≤ 1) :
    regionIntegral A v (voronoiCell k) =
      regionIntegral A v (majorRegion A) +
      regionIntegral A v (rkBall k n \ majorRegion A) +
      regionIntegral A v (voronoiCell k \ rkBall k n) := by
  let V := voronoiCell k
  let B := rkBall k n
  let G := majorRegion A
  have hB : B ⊆ V := rkBall_subset_voronoi k n hR
  have hG : G ⊆ B := fun _ h => h.1
  have hf := integrable_voronoi A v
  have hVmeas := (voronoiCell_isClosed k).measurableSet
  have hBmeas := rkBall_measurable k n
  have hGmeas := majorRegion_measurable A
  unfold regionIntegral
  change (∫ x in V, (tiltIntegrand A v x).re) = _
  calc
    _ = (∫ x in B, (tiltIntegrand A v x).re) +
        ∫ x in V \ B, (tiltIntegrand A v x).re := by
      rw [← setIntegral_union Set.disjoint_sdiff_right (hVmeas.diff hBmeas)
        (hf.mono_set hB) (hf.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hB]
    _ = _ := by
      rw [← setIntegral_union Set.disjoint_sdiff_right (hBmeas.diff hGmeas)
        (hf.mono_set (hG.trans hB)) (hf.mono_set (Set.sdiff_subset.trans hB)),
        Set.union_sdiff_cancel hG]

end HadamardCount.PartialHadamard
