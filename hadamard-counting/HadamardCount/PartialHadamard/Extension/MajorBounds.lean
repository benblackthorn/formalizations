/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.RegionGeometry
public import HadamardCount.PartialHadamard.Extension.TiltProduct
public import HadamardCount.PartialHadamard.Extension.PartitionCompare
import HadamardCount.PartialHadamard.Extension.ConvexExtensionConcentration
import Mathlib.MeasureTheory.Measure.Real

/-!
# Step 2 of the proof of Lemma 4.2: the major region

On the major region each phase satisfies `|c_j · θ| < π/4`, where the convex extension
equals `-log cos`. At `v = 0` the integrand is the unnormalized weight of `μ_∅`.

For a `k × n` sign matrix with `k, n > 0`, assume `∑_j (c_j · θ)² = n ‖θ‖²` for every `θ`.
If `1/90000 + 2n e^(-π² n / (32k)) ≤ 1/2`, the major region has probability at least `1/2`
under `μ_∅`, so its integral at `v = 0` is at least `Z_∅ / 2`.
The second moment and the Gaussian tails for the phases bound the mass outside the major region.

For `n > 0` and `∑_j (c_j · θ)² = n ‖θ‖²` for every `θ`, the major integral has
absolute value at most `e^(‖v‖²) Z_∅` for every `v`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-- The measure-preserving identification of the Euclidean space `ℝ^k` of `μ_S` with the
product space `Fin k → ℝ` of the Fourier integral. -/
@[expose]
noncomputable def unweightedCoordinates (k : ℕ) :
    ExtensionSpace k ≃ᵐ (Fin k → ℝ) := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm

theorem unweightedCoordinates_preserves (k : ℕ) :
    MeasurePreserving (unweightedCoordinates k) :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)

theorem unweightedConvexExtensionWeight_integrable {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0<α) (hG : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    Integrable (convexExtensionProductWeight A S) :=
  (unweightedCoordinates_preserves k).symm.integrable_comp_of_integrable
    (convexExtensionWeight_integrable A S α hα hG)

theorem unweightedConvexExtensionWeight_integral {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) :
    (∫ x, convexExtensionProductWeight A S x) = convexExtensionPartition A S :=
  (unweightedCoordinates_preserves k).symm.integral_comp'
    (g := convexExtensionWeight A S)

/-- The probability of a measurable set `D` under `μ_S` is `∫_D e^(-V_S) / Z_S`. -/
theorem convexExtensionMeasure_real_preimage {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n)) (D : Set (Fin k → ℝ))
    (hD : MeasurableSet D) (α : ℝ) (hα : 0<α)
    (hG : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    (convexExtensionMeasure A S).real ((unweightedCoordinates k) ⁻¹' D) =
      (∫ x in D, convexExtensionProductWeight A S x) / convexExtensionPartition A S := by
  let e := unweightedCoordinates k
  let D' := e ⁻¹' D
  have hD' : MeasurableSet D' := e.measurable hD
  have hZ := convexExtensionPartition_pos A S α hα hG
  have hi : Integrable (convexExtensionDensity A S) :=
    (convexExtensionWeight_integrable A S α hα hG).div_const
      (convexExtensionPartition A S)
  have hμ : (convexExtensionMeasure A S) D' =
      ENNReal.ofReal (∫ x in D', convexExtensionDensity A S x) := by
    unfold convexExtensionMeasure
    rw [withDensity_apply _ hD']
    exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ (fun _ => div_nonneg (Real.exp_nonneg _) hZ.le))).symm
  have hz : 0 ≤ ∫ x in D', convexExtensionDensity A S x :=
    integral_nonneg (fun _ => div_nonneg (Real.exp_nonneg _) hZ.le)
  unfold Measure.real
  rw [hμ, ENNReal.toReal_ofReal hz]
  change (∫ x in D', convexExtensionWeight A S x / convexExtensionPartition A S) = _
  rw [integral_div]
  exact congrArg (fun y : ℝ => y / convexExtensionPartition A S)
    ((unweightedCoordinates_preserves k).setIntegral_preimage_emb e.measurableEmbedding
      (convexExtensionProductWeight A S) D)

private theorem convexExtensionMeasure_normSq {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0 < α) (hG : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x) :
    Integrable (fun x : ExtensionSpace k => ‖x‖^2) (convexExtensionMeasure A S) ∧
      (∫ x, ‖x‖^2 ∂convexExtensionMeasure A S) ≤ (k:ℝ)/α := by
  let u (i : Fin k) : ExtensionSpace k := EuclideanSpace.single i 1
  have hInner (i : Fin k) (x : ExtensionSpace k) : ⟪u i,x⟫_ℝ = x i := by
    simp [u, EuclideanSpace.inner_single_left]
  have hNorm (i : Fin k) : ‖u i‖^2 = 1 := by simp [u]
  have hi (i : Fin k) :
      Integrable (fun x : ExtensionSpace k => (x i) ^ 2) (convexExtensionMeasure A S) := by
    simpa only [hInner] using
      (subgaussian_integrable_sq (convexExtensionMeasure_subgaussian A S α hα hG (u i)))
  constructor
  · simpa only [EuclideanSpace.real_norm_sq_eq] using integrable_finsetSum Finset.univ
      (fun i _ => hi i)
  · simp only [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    calc
      _ ≤ ∑ i : Fin k, α⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi'
        simpa only [hInner, hNorm, mul_one] using
          convexExtensionMeasure_linear_secondMoment A S α hα hG (u i)
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

private theorem convexExtensionMeasure_column_abs_tail {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (S : Finset (Fin n))
    (α : ℝ) (hα : 0<α) (hG : ∀ x, α*‖x‖^2 ≤ retainedSquares A S x)
    (hA : IsSignMatrix k n A) (j : Fin n) (a : ℝ) (ha : 0≤a) :
    (convexExtensionMeasure A S).real {x | a≤|phaseLinear A j x|} ≤
      2*Real.exp (-a^2/(2*(k:ℝ)/α)) := by
  let μ := convexExtensionMeasure A S
  let _ : IsProbabilityMeasure μ := convexExtensionMeasure_probability A S α hα hG
  have h := convexExtensionMeasure_subgaussian A S α hα hG (columnVector A j)
  have hR := h.measure_ge_le ha
  have hL := h.neg.measure_ge_le ha
  change μ.real {x | a≤⟪columnVector A j,x⟫_ℝ} ≤
    Real.exp (-a^2/(2*(α⁻¹*‖columnVector A j‖^2))) at hR
  change μ.real {x | a≤ -⟪columnVector A j,x⟫_ℝ} ≤
    Real.exp (-a^2/(2*(α⁻¹*‖columnVector A j‖^2))) at hL
  have he : 2*(α⁻¹*(k:ℝ)) = 2*(k:ℝ)/α := by ring
  rw [columnVector_normSq A hA j, he] at hR hL
  simp_rw [columnVector_inner] at hR hL
  have hsub :
      {x | a≤|phaseLinear A j x|} ⊆
        {x | a≤phaseLinear A j x} ∪ {x | a≤ -phaseLinear A j x} := by
    intro x hx
    change a≤|phaseLinear A j x| at hx
    by_cases h0 : 0 ≤ phaseLinear A j x
    · left
      simpa [abs_of_nonneg h0] using hx
    · right
      simpa [abs_of_neg (lt_of_not_ge h0)] using hx
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Let `A` be a `k × n` sign matrix with `k, n > 0` and `∑_j (c_j · θ)² = n ‖θ‖²`
for every `θ`. If `1/90000 + 2n e^(-π² n / (32k)) ≤ 1/2`, then the major region has
probability at least `1/2` under `μ_∅`. -/
theorem majorRegion_probability_ge_half {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (hk : 0<k) (hn : 0<n)
    (hA : IsSignMatrix k n A)
    (hG : ∀ x, retainedSquares A ∅ x=(n:ℝ)*‖x‖^2)
    (hBound : (1:ℝ)/90000 + 2*(n:ℝ)*Real.exp (-Real.pi^2*(n:ℝ)/(32*(k:ℝ))) ≤ 1/2) :
    (1:ℝ)/2 ≤ (convexExtensionMeasure A ∅).real
      ((unweightedCoordinates k) ⁻¹' majorRegion A) := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hk' : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  have hg : ∀ x, (n:ℝ)*‖x‖^2≤retainedSquares A ∅ x := fun x => (hG x).ge
  let μ := convexExtensionMeasure A ∅
  let _ : IsProbabilityMeasure μ := convexExtensionMeasure_probability A ∅ n hn' hg
  let G := (unweightedCoordinates k) ⁻¹' majorRegion A
  let R := {x : ExtensionSpace k | (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2≤‖x‖^2}
  let B (j : Fin n) := {x : ExtensionSpace k | Real.pi/4≤|phaseLinear A j x|}
  have hCover : Gᶜ ⊆ R ∪ ⋃ j, B j := by
    intro x hx
    by_contra hx'
    apply hx
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx'
    refine ⟨?_, ?_⟩
    · have h : ‖x‖^2 < (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2 := lt_of_not_ge hx'.1
      simpa [rkBall, unweightedCoordinates, squaredNorm,
        EuclideanSpace.real_norm_sq_eq] using h
    · intro j
      exact lt_of_not_ge (hx'.2 j)
  have hR : μ.real R≤(1:ℝ)/90000 := by
    obtain ⟨hi, hm⟩ := convexExtensionMeasure_normSq A ∅ n hn' hg
    have hM := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (fun x : ExtensionSpace k => sq_nonneg ‖x‖)) hi
      ((300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2)
    have he : (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2=90000*((k:ℝ)/(n:ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    change (300*Real.sqrt ((k:ℝ)/(n:ℝ)))^2 * μ.real R ≤ _ at hM
    rw [he] at hM
    have hp : 0 < (k:ℝ)/(n:ℝ) := div_pos hk' hn'
    exact (le_of_mul_le_mul_left (show (k:ℝ)/(n:ℝ)*(μ.real R) ≤
      (k:ℝ)/(n:ℝ)*(1/90000) by nlinarith [hM.trans hm]) hp)
  have hB (j : Fin n) : μ.real (B j) ≤
      2*Real.exp (-Real.pi^2*(n:ℝ)/(32*(k:ℝ))) := by
    have hh := convexExtensionMeasure_column_abs_tail A ∅ n hn' hg hA j
      (Real.pi/4) (by positivity)
    have he : -(Real.pi/4)^2/(2*(k:ℝ)/(n:ℝ)) =
        -Real.pi^2*(n:ℝ)/(32*(k:ℝ)) := by field_simp [hn'.ne', hk'.ne']; ring
    simpa [B, he] using hh
  have hComp : μ.real Gᶜ ≤ 1/2 := calc
    _ ≤ μ.real (R ∪ ⋃ j, B j) := measureReal_mono hCover
    _ ≤ μ.real R+μ.real (⋃ j, B j) := measureReal_union_le _ _
    _ ≤ (1:ℝ)/90000+∑ j : Fin n, μ.real (B j) :=
      add_le_add hR (measureReal_iUnion_fintype_le B)
    _ ≤ _ := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hB j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      nlinarith only [h, hBound]
  have hTotal : 1 ≤ μ.real G+μ.real Gᶜ := by
    simpa [Set.union_compl_self] using (measureReal_union_le (μ := μ) G Gᶜ)
  linarith

/-- Under the same hypotheses, the integral of the integrand at `v = 0` over the major region is
at least `Z_∅ / 2`. -/
theorem majorRegion_lower {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℤ) (hk : 0<k) (hn : 0<n)
    (hA : IsSignMatrix k n A)
    (hG : ∀ x, retainedSquares A ∅ x=(n:ℝ)*‖x‖^2)
    (hBound : (1:ℝ)/90000 + 2*(n:ℝ)*Real.exp (-Real.pi^2*(n:ℝ)/(32*(k:ℝ))) ≤ 1/2) :
    convexExtensionPartition A ∅/2 ≤ regionIntegral A (fun _ => 0)
      (majorRegion A) := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hg : ∀ x, (n:ℝ)*‖x‖^2≤retainedSquares A ∅ x := fun x => (hG x).ge
  have hp := majorRegion_probability_ge_half A hk hn hA hG hBound
  rw [convexExtensionMeasure_real_preimage A ∅ _ (majorRegion_measurable A) n hn' hg] at hp
  have hZ := convexExtensionPartition_pos A ∅ n hn' hg
  have h := (le_div_iff₀ hZ).1 hp
  unfold regionIntegral
  rw [setIntegral_congr_fun (majorRegion_measurable A)
    (fun θ hθ => tilt_zero_eq_convexExtensionProduct A θ (fun j => (hθ.2 j).le))]
  linarith

/-- On a measurable set `D` where every column outside `S` has `|c_j · θ| ≤ π/4`, and when
`∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²`, the integral of the integrand over `D` is at most
`e^(‖v‖²) ∫_D e^(-V_S)` in absolute value. -/
theorem region_abs_le_convexExtensionWeight {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) (S : Finset (Fin n)) (D : Set (Fin k → ℝ))
    (hD : MeasurableSet D)
    (hSmall : ∀ θ ∈ D, ∀ j ∉ S, |columnPhase A θ j| ≤ Real.pi/4)
    (α : ℝ) (hα : 0<α) (hG : ∀ x, α*‖x‖^2≤retainedSquares A S x) :
    |regionIntegral A v D| ≤
      Real.exp (squaredNorm v) * ∫ θ in D, convexExtensionProductWeight A S θ := by
  let f (θ : Fin k → ℝ) := (tiltIntegrand A v θ).re
  let g := convexExtensionProductWeight A S
  have hf : Continuous f := by
    change Continuous (fun θ => (tiltIntegrand A v θ).re)
    unfold tiltIntegrand columnPhase
    fun_prop
  have hg : IntegrableOn g D :=
    (unweightedConvexExtensionWeight_integrable A S α hα hG).integrableOn
  have heq : ∀ᵐ θ ∂volume.restrict D, ‖f θ‖ ≤ Real.exp (squaredNorm v)*g θ := by
    filter_upwards [ae_restrict_mem hD] with θ hθ
    exact (Complex.abs_re_le_norm (tiltIntegrand A v θ)).trans
      (tilt_norm_le_convexExtensionProduct A S v θ (hSmall θ hθ))
  have hG' := hg.const_mul (Real.exp (squaredNorm v))
  have hF : IntegrableOn f D := hG'.mono' hf.aestronglyMeasurable heq
  unfold regionIntegral
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm f).trans (integral_mono_ae hF.norm hG' heq)

/-- For `n > 0` and `∑_j (c_j · θ)² = n ‖θ‖²` for every `θ`, the major integral has
absolute value at most `e^(‖v‖²) Z_∅` for every `v`. -/
theorem majorRegion_upper {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (v : Fin n → ℝ) (hn : 0<n)
    (hG : ∀ x, retainedSquares A ∅ x=(n:ℝ)*‖x‖^2) :
    |regionIntegral A v (majorRegion A)| ≤
      Real.exp (squaredNorm v) * convexExtensionPartition A ∅ := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hg : ∀ x, (n:ℝ)*‖x‖^2≤retainedSquares A ∅ x := fun x => (hG x).ge
  apply (region_abs_le_convexExtensionWeight A v ∅ _ (majorRegion_measurable A)
    (fun θ hθ j _ => (hθ.2 j).le) n hn' hg).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← unweightedConvexExtensionWeight_integral A ∅]
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => Real.exp_nonneg _)
    (unweightedConvexExtensionWeight_integrable A ∅ n hn' hg)

end HadamardCount.PartialHadamard
