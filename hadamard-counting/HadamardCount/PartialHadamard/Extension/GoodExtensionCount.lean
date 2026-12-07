/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import HadamardCount.PartialHadamard.Extension.FourierFold
import HadamardCount.PartialHadamard.Extension.InnerBounds
import HadamardCount.PartialHadamard.Extension.InnerNormBound
import HadamardCount.PartialHadamard.Extension.OuterBounds
import HadamardCount.PartialHadamard.Survival.NearPhase
import HadamardCount.PartialHadamard.Survival.NearScore
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 4.2

For a good `k × n` partial Hadamard matrix with first row `1_n`, `n ≥ 10^32`, `4 ∣ n` and
`1 ≤ k ≤ t ≤ c_* n / log n`, where `c_*` is `cStar`, the estimates of
`RegionBounds` hold with `C = 1/2` for the normalizing integral `Z_∅` of the even convex
extension of `-log cos`. With `good_extension_count_of_partition_regions` this proves
Lemma 4.2 (`good_extension_count_of_good`).
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory

private noncomputable def innerSupportBound (k : ℕ) : ℕ :=
  ⌊(16/Real.pi^2)*(300:ℝ)^2*(k:ℝ)⌋₊

private theorem innerSupportBound_le (k : ℕ) : innerSupportBound k≤160000*k := by
  have hπ : (9:ℝ)≤Real.pi^2 := by
    nlinarith [Real.pi_gt_three, mul_pos Real.pi_pos (sub_pos.mpr Real.pi_gt_three)]
  have hB : 16/Real.pi^2≤(16:ℝ)/9 := (div_le_iff₀ (by positivity : 0<Real.pi^2)).2
    (by linarith)
  unfold innerSupportBound
  exact_mod_cast (Nat.floor_le (by positivity :
    0≤(16/Real.pi^2)*(300:ℝ)^2*(k:ℝ))).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hB (by positivity : 0≤(k:ℝ))] :
        (16/Real.pi^2)*(300:ℝ)^2*(k:ℝ)≤160000*(k:ℝ))

private theorem innerSupportBound_le_maxSupportSize {k n t : ℕ} (hkt : k≤t) (hn : 3≤n) :
    innerSupportBound k≤maxSupportSize n t := by
  unfold innerSupportBound maxSupportSize
  apply Nat.floor_mono
  have hLn := log_ge_one_of_large hn
  have hkt' : (k:ℝ)≤(t:ℝ) := by exact_mod_cast hkt
  have hp := mul_le_mul_of_nonneg_left hLn (by positivity : 0≤(t:ℝ))
  have hA : (300:ℝ)^2*(k:ℝ)≤(1200:ℝ)^2*(t:ℝ)*Real.log (n:ℝ) := by
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hA (by positivity : 0≤16/Real.pi^2)

private theorem badColumns_card_le {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsPartialHadamard k n A) (hn : 0<n) (θ : Fin k → ℝ)
    (hθ : θ∈rkBall k n) :
    (badColumns A θ).card≤ innerSupportBound k := by
  classical
  let S := badColumns A θ
  have hs (j : Fin n) (hj : j∈S) : Real.pi/4≤|columnPhase A θ j| := by
    change j ∈ Finset.univ.filter (fun j => Real.pi/4≤|columnPhase A θ j|) at hj
    exact (Finset.mem_filter.mp hj).2
  have h := large_phase_card_le_of_gram hA θ S hs
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hθ' : squaredNorm θ < (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2 := hθ
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hθ'
  have hu := mul_le_mul_of_nonneg_left hθ'.le hn'.le
  have he : (n:ℝ)*((300:ℝ)^2*((k:ℝ)/(n:ℝ)))=(300:ℝ)^2*(k:ℝ) := by
    field_simp [hn'.ne']
  rw [he] at hu
  apply (Nat.le_floor_iff (by positivity)).2
  exact h.trans (by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hu (by positivity : 0≤16/Real.pi^2))

private theorem normalized_row_sums {k n : ℕ} (hk : 0<k) (A : Matrix (Fin k) (Fin n) ℤ)
    (hA : IsPartialHadamard k n A) (hNormalize : firstRowOnes hk A) :
    ∀ i : Fin k, (∑ j, A i j)= if i=⟨0,hk⟩ then (n:ℤ) else 0 := by
  intro i
  have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ => M i ⟨0,hk⟩) hA.2
  change (∑ j, A i j*A ⟨0,hk⟩ j) = _ at h
  change ∀ j : Fin n, A ⟨0,hk⟩ j = 1 at hNormalize
  have hl : (∑ j, A i j*A ⟨0,hk⟩ j) = ∑ j, A i j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hNormalize j, mul_one]
  rw [hl] at h
  by_cases hi : i=⟨0,hk⟩ <;> simpa [Matrix.one_apply, hi] using h

private theorem retainedSquares_empty {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℤ}
    (hA : IsPartialHadamard k n A) (x : ExtensionSpace k) :
    retainedSquares A ∅ x = (n:ℝ)*‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h := full_column_normSq hA (fun i => x i)
  simpa [retainedSquares, phaseLinear, columnPhase, squaredNorm] using h

private theorem region_bounds {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (hn : 10^32≤n) (hk : 0<k) (hkt : k≤t) (hdiv : 4∣n)
    (hT : (t:ℝ)≤cStar*(n:ℝ)/Real.log (n:ℝ))
    (hA : IsPartialHadamard k n A) (hNormalize : firstRowOnes hk A)
    (nets : SupportedNets n t) (hGood : IsGood nets A) :
    RegionBounds A (1/2:ℝ) (convexExtensionPartition A ∅) := by
  have hn0 : 0<n := by omega
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn0
  have hLn := log_ge_one_of_large (show 3≤n by omega)
  have hLn0 : 0<Real.log (n:ℝ) := by linarith
  have hT' : (t:ℝ)*Real.log (n:ℝ)≤(n:ℝ)/10^19 := by
    have hh := (le_div_iff₀ hLn0).1 hT
    simpa [cStar, div_eq_mul_inv, mul_comm] using hh
  have hkt' : (k:ℝ)≤(t:ℝ) := by exact_mod_cast hkt
  have hK := (mul_le_mul_of_nonneg_right hkt' hLn0.le).trans hT'
  have hK' : (k:ℝ)≤(n:ℝ)/10^19 := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hLn (by positivity)).trans hK
  have hkn : k≤n := by exact_mod_cast (by linarith : (k:ℝ)≤(n:ℝ))
  let L := innerSupportBound k
  have hCap := innerSupportBound_le k
  have hLn' : L≤n := by
    apply hCap.trans
    exact_mod_cast (by linarith : 160000*(k:ℝ)≤(n:ℝ))
  have hLside := innerSupportBound_le_maxSupportSize hkt (show 3≤n by omega)
  have hWhole := retainedSquares_empty hA
  have hBpos (s : ℕ) (hs : 1≤s) (hSL : s≤L) : 0 < innerNormBound n t s := by
    have hrl : (1:ℝ)≤(s:ℝ) := by exact_mod_cast hs
    have hsn : (s:ℝ)≤(n:ℝ) := by exact_mod_cast hSL.trans hLn'
    have hlog := Real.log_nonneg ((le_div_iff₀ (by linarith : 0<(s:ℝ))).2
      (by linarith : 1*(s:ℝ)≤(n:ℝ)))
    have hMax : (1:ℝ)≤((max t 10:ℕ):ℝ) := by exact_mod_cast (show 1≤max t 10 by omega)
    unfold innerNormBound
    positivity
  have hRestr (S : Finset (Fin n)) (hS : S∈innerSupports n L)
      (x : ExtensionSpace k) :
      (∑ j ∈ S, (phaseLinear A j x)^2) ≤
        innerNormBound n t S.card*‖x‖^2 := by
    have hS' : 1≤S.card ∧ S.card≤L := by simpa [innerSupports] using hS
    have hh := restricted_column_normSq_of_netSumLe (show 2≤n by omega) hT hk hA.1 nets hGood.1
      hS'.1 (hS'.2.trans hLside) (fun i => x i)
    simpa [innerNormBound, Nat.cast_max, columnPhase, phaseLinear, squaredNorm,
      EuclideanSpace.real_norm_sq_eq] using hh
  have hRetain (S : Finset (Fin n)) (hS : S∈innerSupports n L)
      (x : ExtensionSpace k) : (n:ℝ)/2*‖x‖^2≤retainedSquares A S x := by
    have hS' : 1≤S.card ∧ S.card≤L := by simpa [innerSupports] using hS
    have hCost := innerNormBound_le_half hn hK hT' hS'.1 (hS'.2.trans hCap)
    have hSub := (hRestr S hS x).trans (mul_le_mul_of_nonneg_right hCost (sq_nonneg ‖x‖))
    have hEq :
        retainedSquares A S x+∑ j ∈ S, (phaseLinear A j x)^2 =
          retainedSquares A ∅ x := by
      simp [retainedSquares]
    rw [hWhole x] at hEq
    linarith
  have hGeom := major_bound_small_height hk (show 3≤n by omega) hK
  have hZ := convexExtensionPartition_pos A ∅ n hn' (fun x => (hWhole x).ge)
  have hPart := convexExtensionPartition_lower A hn0 hA.1 hWhole
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extension_mass_regions A ⟨0,hk⟩ hdiv hA.1
      (normalized_row_sums hk A hA hNormalize) hGeom.1
  · simpa only [isotropicGaussianIntegral, show -(k:ℝ)^2/(2*(n:ℝ)) =
        -(1/2:ℝ)*(k:ℝ)^2/(n:ℝ) by ring] using hPart
  · exact majorRegion_lower A hk hn0 hA.1 hWhole hGeom.2
  · intro v _
    exact majorRegion_upper A v hn0 hWhole
  · intro v _
    have hI := innerRegion_explicit_bound A v hn0 hA.1 L (innerNormBound n t)
      hBpos (badColumns_card_le hA hn0) hRetain hRestr
    have hB := inner_bound_small_height hn hkn hLn' hCap hK hT'
    exact hI.trans (by
      have hB' := mul_le_mul_of_nonneg_left hB
        (mul_nonneg (Real.exp_nonneg (squaredNorm v)) hZ.le)
      linarith)
  · intro v hv
    have hPhase (θ : Fin k → ℝ) (hθ : θ∈voronoiCell k) :
        (n:ℝ)/1000*min (squaredNorm θ) 1 ≤
          ∑ j, (Real.sin (columnPhase A θ j))^2 := by
      have hh := hGood.2 θ hθ
      simpa [kappa, phaseSum, columnPhase, squaredNorm,
        div_eq_mul_inv, mul_comm] using hh
    have hO := outerRegion_explicit_bound A v hv hn0 hPhase
    have hOut := outer_bound_small_height hk (show 32000≤n by omega) hkn
      (hK.trans (by linarith : (n:ℝ)/10^19≤(n:ℝ)/6000))
    have hBound := hOut.trans
      ((div_le_div_iff_of_pos_right (by norm_num : 0<(100:ℝ))).2
        (by simpa [isotropicGaussianIntegral] using hPart))
    exact hO.trans (by
      have hB := mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg (squaredNorm v))
      linarith)

/-- Lemma 4.2. Let `n ≥ n₁ = 10^32` with `4 ∣ n`, let `1 ≤ k ≤ t ≤ c_* n / log n`, and let `A` be a
good `k × n` partial Hadamard matrix with first row `1_n`. Then
`ext(A) ≥ (6/25) 2^n (8/(πn))^(k/2) e^(-k²/(2n))`, `E[e^(x·v)] ≤ 3 e^(‖v‖²)` for
`‖v‖_∞ ≤ 1`, and `E[e^((x·w)²/100)] ≤ 11/5` for `‖w‖ ≤ 1`, where `x` is uniform among the
sign vectors orthogonal to every row of `A`. The proof uses conditions (I1) and (I2), the
even convex extension of `-log cos`, and the Prékopa–Leindler inequality. -/
theorem good_extension_count_of_good {k n t : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (hn : 10^32≤n) (hk : 0<k) (hkt : k≤t) (hdiv : 4∣n)
    (hT : (t:ℝ)≤cStar*(n:ℝ)/Real.log (n:ℝ))
    (hA : IsPartialHadamard k n A) (hNormalize : firstRowOnes hk A)
    (nets : SupportedNets n t) (hGood : IsGood nets A) :
    ((6/25:ℝ)*(2:ℝ)^n*(8/(Real.pi*(n:ℝ)))^((k:ℝ)/2) *
      Real.exp (-(1/2:ℝ)*(k:ℝ)^2/(n:ℝ)) ≤ (extensionCount A:ℝ)) ∧
    (∀ v : Fin n → ℝ, (∀ j, |v j|≤1) →
      extensionAverage A (fun x => Real.exp (extensionDot x v))≤
        3*Real.exp (squaredNorm v)) ∧
    (∀ w : Fin n → ℝ, squaredNorm w≤1 →
      extensionAverage A (fun x => Real.exp ((1/100:ℝ)*(extensionDot x w)^2))≤11/5) :=
  good_extension_count_of_partition_regions A (by omega) (1/2:ℝ) _
    (region_bounds A hn hk hkt hdiv hT hA hNormalize nets hGood)

end HadamardCount.PartialHadamard
