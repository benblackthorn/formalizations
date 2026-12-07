/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.ExtensionFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lemma 4.2 from estimates on three regions

The regional integrals use the Voronoi cell `𝓕_k`, the open ball of radius `300 √(k/n)`,
the major region, and the integrand `∏_j cos(c_j · θ - i v_j)`. `RegionBounds` includes the
folded Fourier identity and the estimates of Steps 1 to 4 for a normalizing constant `Z`.
For `n > 0`, `good_extension_count_of_partition_regions` derives the conclusions of
Lemma 4.2 from these hypotheses. `good_extension_count_of_taylor_truncation` takes
the same hypotheses with `Z` the normalizing integral of the truncated Taylor series `P_M`
of `-log cos`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory

/-- The open ball of radius `300 √(k/n)` about `0`. -/
@[expose]
noncomputable def rkBall (k n : ℕ) : Set (Fin k → ℝ) :=
  {θ | squaredNorm θ < (300 * Real.sqrt ((k : ℝ) / (n : ℝ))) ^ 2}

/-- The major region: the points of the ball of radius `300 √(k/n)` with `|c_j · θ| < π/4`
for every column `j`. -/
@[expose]
noncomputable def majorRegion {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) : Set (Fin k → ℝ) :=
  {θ ∈ rkBall k n | ∀ j, |columnPhase A θ j| < Real.pi / 4}

/-- The integrand `∏_j cos(c_j · θ - i v_j)` of the Fourier formula. -/
@[expose]
noncomputable def tiltIntegrand {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) (θ : Fin k → ℝ) : ℂ :=
  ∏ j, Complex.cos ((columnPhase A θ j : ℂ) - Complex.I * (v j : ℂ))

/-- The integral of the real part of the integrand over `D`. -/
@[expose]
noncomputable def regionIntegral {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) (D : Set (Fin k → ℝ)) : ℝ :=
  ∫ θ in D, (tiltIntegrand A v θ).re

/-- The coefficient `a_{2m} = (1/m)(2/π)^(2m) ∑_{ℓ≥0} (2ℓ + 1)^(-2m)` of `x^(2m)` in the Taylor
series of `-log cos x`, for `m ≥ 1`. -/
@[expose]
noncomputable def taylorCoefficient (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * (2 / Real.pi) ^ (2*m) *
    ∑' r : ℕ, (1 / ((2 * (r : ℝ) + 1) ^ (2*m)))

/-- The truncated Taylor series `P_M(x) = ∑_{m=1}^M a_{2m} x^(2m)`, with `M = ⌈log₂ n⌉`. -/
@[expose]
noncomputable def taylorTruncation (n : ℕ) (x : ℝ) : ℝ :=
  let M : ℕ := ⌈Real.log (n : ℝ) / Real.log 2⌉₊
  ∑ j ∈ Finset.range M, taylorCoefficient (j+1) * x ^ (2*(j+1))

/-- The normalizing integral `∫ exp(-∑_{j∉S} P_M(c_j · θ)) dθ` over `ℝ^k`. -/
@[expose]
noncomputable def extensionPartition {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) : ℝ :=
  ∫ θ : Fin k → ℝ, Real.exp (-
    ∑ j ∈ Finset.univ \ S, taylorTruncation n (columnPhase A θ j))

/-- `2^(-n) ∑_{Ax=0} e^(x·v)`, the sum over the sign vectors orthogonal to every row of `A`. -/
@[expose]
noncomputable def extensionMass {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (v : Fin n → ℝ) : ℝ :=
  (∑ x ∈ extensionWords A, Real.exp (extensionDot x v)) / (2 : ℝ)^n

/-- The factor `(1/2)(2/π)^k` of the folded Fourier formula. -/
@[expose]
noncomputable def foldFactor (k : ℕ) : ℝ := (1 / 2 : ℝ) * (2 / Real.pi)^k

private theorem foldFactor_pos (k : ℕ) : 0 < foldFactor k := by
  unfold foldFactor
  positivity

private theorem extensionMass_zero {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) :
    extensionMass A (fun _ => 0) = (extensionCount A : ℝ) / (2 : ℝ)^n := by
  simp [extensionMass, extensionCount, extensionDot]

/-- The hypotheses from Steps 1 to 4 of the proof of Lemma 4.2. The folded Fourier formula
expresses `extensionMass` as `foldFactor k` times the sum of the three regional integrals.
The normalizing constant satisfies `Z ≥ (2π/n)^(k/2) e^(-Ck²/n)`.
At `v = 0` the major integral is at least `Z/2`.
For `‖v‖_∞ ≤ 1`, the major integral has absolute value at most `e^(‖v‖²) Z`.
Each of the other two integrals has absolute value at most `e^(‖v‖²) Z / 100`.

Under the hypotheses of Lemma 4.2, the module
`HadamardCount.PartialHadamard.Extension.GoodExtensionCount` proves these estimates for
the normalizing integral of the even convex extension of `-log cos`. -/
structure RegionBounds {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (C Z : ℝ) : Prop where
  foldedFourier : ∀ v : Fin n → ℝ, extensionMass A v = foldFactor k * (
    regionIntegral A v (majorRegion A) +
    regionIntegral A v (rkBall k n \ majorRegion A) +
    regionIntegral A v (voronoiCell k \ rkBall k n))
  partitionLower :
    (2 * Real.pi / (n : ℝ)) ^ ((k : ℝ)/2) * Real.exp (-C * (k : ℝ)^2 / (n : ℝ)) ≤
      Z
  majorLower :
    Z / 2 ≤ regionIntegral A (fun _ => 0) (majorRegion A)
  majorUpper : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
    |regionIntegral A v (majorRegion A)| ≤
      Real.exp (squaredNorm v) * Z
  innerRimBound : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
    |regionIntegral A v (rkBall k n \ majorRegion A)| ≤
      Real.exp (squaredNorm v) * Z / 100
  outerRimBound : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
    |regionIntegral A v (voronoiCell k \ rkBall k n)| ≤
      Real.exp (squaredNorm v) * Z / 100

/-- The estimates of `RegionBounds` for the normalizing integral of `P_M` with no column
removed. -/
abbrev TaylorTruncationInput {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (C : ℝ) : Prop :=
  RegionBounds A C (extensionPartition A ∅)

private theorem gaussianProduct (k n : ℕ) (hn : 0 < n) :
    (2 / Real.pi)^k * (2 * Real.pi / (n : ℝ)) ^ ((k : ℝ)/2) =
      (8 / (Real.pi * (n : ℝ))) ^ ((k : ℝ)/2) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : ((2 : ℝ) / Real.pi)^k =
      ((2 / Real.pi)^ (2 : ℕ)) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 / Real.pi) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) / Real.pi)]
    congr 1
    ring
  rw [hf, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp [hp.ne', hn'.ne']
  ring

/-- For `n > 0`, `RegionBounds` gives the conclusions of Lemma 4.2 with exponent `-Ck²/n`.
It gives `ext(A) ≥ (6/25) 2^n (8/(πn))^(k/2) e^(-Ck²/n)` and two moment bounds.
For `‖v‖_∞ ≤ 1`, `E[e^(x·v)] ≤ 3 e^(‖v‖²)`. For `‖w‖ ≤ 1`, `E[e^((x·w)²/100)] ≤ 11/5`.
At `v = 0` the three regions give at least `12/25` times `Z`. The factor `1/2` in the
folded Fourier formula gives the constant `6/25`. -/
theorem good_extension_count_of_partition_regions {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (hn : 0 < n) (C Z : ℝ)
    (hRegions : RegionBounds A C Z) :
    ((6 / 25 : ℝ) * (2 : ℝ)^n *
        (8 / (Real.pi * (n : ℝ))) ^ ((k : ℝ)/2) *
        Real.exp (-C * (k : ℝ)^2 / (n : ℝ)) ≤ (extensionCount A : ℝ)) ∧
    (∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      extensionAverage A (fun x => Real.exp (extensionDot x v)) ≤
        3 * Real.exp (squaredNorm v)) ∧
    (∀ w : Fin n → ℝ, squaredNorm w ≤ 1 →
      extensionAverage A (fun x => Real.exp ((1/100 : ℝ) * (extensionDot x w)^2)) ≤ 11/5) := by
  let D := foldFactor k
  have hD : 0 < D := foldFactor_pos k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hGauss : 0 <
      (2 * Real.pi / (n : ℝ)) ^ ((k : ℝ)/2) * Real.exp (-C * (k : ℝ)^2 / (n : ℝ)) := by
    apply mul_pos _ (Real.exp_pos _)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hZ : 0 < Z := hGauss.trans_le hRegions.partitionLower
  have hzv : ∀ j : Fin n, |(0 : ℝ)| ≤ 1 := by intro j; norm_num
  have hmass0 : D * ((12 / 25 : ℝ) * Z) ≤ extensionMass A (fun _ => 0) := by
    rw [hRegions.foldedFourier]
    apply mul_le_mul_of_nonneg_left _ hD.le
    have hlo := hRegions.majorLower
    have hi := (abs_le.mp (hRegions.innerRimBound (fun _ => 0) hzv)).1
    have ho := (abs_le.mp (hRegions.outerRimBound (fun _ => 0) hzv)).1
    simp [squaredNorm] at hi ho
    change Z / 2 ≤ _ at hlo
    change -(Z / 100) ≤ _ at hi ho
    linarith
  have hmass0pos : 0 < extensionMass A (fun _ => 0) :=
    (mul_pos hD (mul_pos (by norm_num) hZ)).trans_le hmass0
  have hcount : 0 < (extensionCount A : ℝ) := by
    rw [extensionMass_zero] at hmass0pos
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^n)).mp hmass0pos
  have hwords : (extensionWords A).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast hcount
  have hmass (v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1) :
      extensionMass A v ≤ D * ((51 / 50 : ℝ) * (Real.exp (squaredNorm v) * Z)) := by
    rw [hRegions.foldedFourier]
    apply mul_le_mul_of_nonneg_left _ hD.le
    have hco := (abs_le.mp (hRegions.majorUpper v hv)).2
    have hri := (abs_le.mp (hRegions.innerRimBound v hv)).2
    have hro := (abs_le.mp (hRegions.outerRimBound v hv)).2
    linarith
  have hmgf (v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1) :
      extensionAverage A (fun x => Real.exp (extensionDot x v)) ≤
        3 * Real.exp (squaredNorm v) := by
    have heq : extensionAverage A (fun x => Real.exp (extensionDot x v)) =
        extensionMass A v / extensionMass A (fun _ => 0) := by
      rw [extensionMass_zero]
      unfold extensionAverage uniformAverage extensionMass extensionCount
      field_simp [show (0 : ℝ) < ((extensionWords A).card : ℝ) from hcount]
    rw [heq]
    apply (div_le_iff₀ hmass0pos).2
    have hb := hmass v hv
    have hc := mul_le_mul_of_nonneg_left hmass0
      (show 0 ≤ 3 * Real.exp (squaredNorm v) by positivity)
    have hd : D * ((51 / 50 : ℝ) * (Real.exp (squaredNorm v) * Z)) ≤
        (3 * Real.exp (squaredNorm v)) * (D * ((12 / 25 : ℝ) * Z)) := by
      have hpositive : 0 ≤ D * Real.exp (squaredNorm v) * Z := by positivity
      nlinarith
    exact hb.trans (hd.trans hc)
  refine ⟨?_, hmgf, ?_⟩
  · have hlo : D * ((12 / 25 : ℝ) * (
        (2 * Real.pi / (n : ℝ)) ^ ((k : ℝ)/2) * Real.exp (-C * (k : ℝ)^2 / (n : ℝ)))) ≤
        extensionMass A (fun _ => 0) :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRegions.partitionLower (by
          norm_num : 0 ≤ (12 / 25 : ℝ))) hD.le).trans
        hmass0
    rw [extensionMass_zero] at hlo
    have hlo' := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ)^n by positivity)).1 hlo
    calc
      _ = _ := by
        rw [← gaussianProduct k n hn]
        dsimp [D, foldFactor]
        ring
      _ ≤ _ := hlo'
  · intro w hw
    exact extensionSquareMoment_of_mgf (extensionWords A) hwords hmgf w hw

/-- For `n > 0`, `TaylorTruncationInput` gives the conclusions of Lemma 4.2 with exponent
`-Ck²/n`. This hypothesis supplies the regional estimates for the truncated Taylor series
`P_M`. -/
theorem good_extension_count_of_taylor_truncation {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (hn : 0 < n) (C : ℝ)
    (hRegions : TaylorTruncationInput A C) :
    ((6 / 25 : ℝ) * (2 : ℝ)^n *
        (8 / (Real.pi * (n : ℝ))) ^ ((k : ℝ)/2) *
        Real.exp (-C * (k : ℝ)^2 / (n : ℝ)) ≤ (extensionCount A : ℝ)) ∧
    (∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
      extensionAverage A (fun x => Real.exp (extensionDot x v)) ≤
        3 * Real.exp (squaredNorm v)) ∧
    (∀ w : Fin n → ℝ, squaredNorm w ≤ 1 →
      extensionAverage A (fun x => Real.exp ((1/100 : ℝ) * (extensionDot x w)^2)) ≤ 11/5) :=
  good_extension_count_of_partition_regions A hn C (extensionPartition A ∅) hRegions

end HadamardCount.PartialHadamard
